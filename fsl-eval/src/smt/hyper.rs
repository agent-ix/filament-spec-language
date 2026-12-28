// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 "Hyper self-composition queries": the script of one `k`-induction
//! query of an HP-2 clause's self-composition product.
//!
//! The script is, in order: `(set-logic QF_LIA)`; the `declare-const`
//! commands position by position (each trace variable's copy `s<i>.<t>` in
//! quantifier order, then `m<i>`); the range assertions; for `InductionBase`
//! each variable's initial-state predicate on its copy 0; one joint-step
//! assertion per step; the monitor implications; for `InductionStep` the
//! pairwise distinctness and the property assertions at the positions before
//! the last; the negated property; `(check-sat)`.
//!
//! The identity checks of `encode_hyper_query` (hyper-form, subject-binding,
//! instance-binding, product-identity) are `fsl-replay-engine`'s; this entry runs
//! the stages after them.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::hyper::{CheckedHyperClause, CheckedStepPredicate, StepRead};
use filament_checked::model::observation::Observation;
use filament_checked::model::temporal::{
    CheckedFormula, FormulaNode, FormulaNodeId, UnaryTemporal,
};
use filament_exact::{Bounds, Integer, Stop, StorageBudget};
use filament_semantic_value::location::ExpressionOwner as Origin;
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;

use crate::context::EvalContext;
use crate::hyper::{CheckedStepMatch, MatchReading, ParameterBinding, StepLabel, StepMatch};
use crate::model_subject::ModelSubject;
use crate::simulation::model::{ModelSystem, SymbolicSubject};
use crate::simulation::NotSimulated;
use crate::smt::expression::{Components, Reader, Sym, Views};
use crate::smt::layout::{StateCopy, StateLayout, StateRef};
use crate::smt::monitor::MonitorTable;
use crate::smt::query::{letter_term, monitor_constant, script_bytes, too_large, Disjuncts};
use crate::smt::relation::{
    applications, check_domains, declare_parameters, has_symbolic_parameters, parameter_ranges,
    symbolic_parameter_count, Application, CopyFacts, StepRelation,
};
use crate::smt::script::{ChargedTerms, Script, Sort, Term};
use crate::smt::{Measure, Refusal, SmtEncodingLimits, SmtEncodingRefusal, SmtQueryKind};

/// [`SmtEncodingRefusal::fault`], this module's name for the constructor.
const FAULT: fn(&'static str) -> SmtEncodingRefusal = SmtEncodingRefusal::fault;

/// Lower one checked `μ_U` conjunct for a tuple containing symbolic
/// operation arguments.
#[implements("FR-315-AC-73")]
fn symbolic_match_predicate(
    predicate: &CheckedStepPredicate,
    step: u64,
    digits: &[usize],
    dense: &[usize],
    quantifiers: &[filament_checked::model::hyper::CheckedQuantifier],
    symbolics: &[SymbolicSubject<'_>],
    layouts: &[StateLayout],
    apps: &[Vec<Application<'_, '_>>],
    bounds: &Bounds,
    storage: &StorageBudget,
    clause_name: &str,
) -> Result<(Term, Term), SmtEncodingRefusal> {
    let mut slots = Vec::new();
    for read in predicate.slots() {
        let trace = match read {
            StepRead::Operation { trace } | StepRead::Receiver { trace, .. } => trace,
            StepRead::Argument(argument) => argument.trace(),
            StepRead::Stutter => {
                slots.push(Some(Sym::String("stutter".to_owned())));
                continue;
            }
        };
        let variable = quantifiers
            .iter()
            .position(|quantifier| quantifier.variable() == trace)
            .ok_or_else(|| FAULT("a match read names a trace variable"))?;
        let at = *dense
            .get(variable)
            .ok_or_else(|| FAULT("a trace variable has a subject"))?;
        let digit = *digits
            .get(variable)
            .ok_or_else(|| FAULT("a trace variable has a selected step"))?;
        let symbolic = symbolics
            .get(at)
            .ok_or_else(|| FAULT("a trace variable has a subject"))?;
        let application = apps
            .get(at)
            .and_then(|applications| applications.get(digit));
        let copy = StateCopy::hyper(step, trace);
        match read {
            StepRead::Operation { .. } => slots.push(Some(Sym::String(application.map_or_else(
                || "stutter".to_owned(),
                |application| application.operation().text.clone(),
            )))),
            StepRead::Receiver {
                object: expected, ..
            } => {
                let receiver = if let Some(application) = application {
                    let object = symbolic
                        .objects
                        .get(application.receiver())
                        .ok_or_else(|| FAULT("an application receiver is in its subject"))?;
                    if symbolic
                        .types
                        .conforms(&object.type_id, expected, bounds, storage)?
                    {
                        Some(application.receiver())
                    } else {
                        None
                    }
                } else {
                    None
                };
                slots.push(Some(Sym::Option {
                    present: Term::literal(receiver.is_some()),
                    value: Box::new(Sym::Object(receiver.unwrap_or(0))),
                }));
            }
            StepRead::Argument(argument) => {
                let value = if let Some(application) = application
                    .filter(|application| application.operation().matches_key(argument.operation()))
                {
                    application
                        .argument_symbols(symbolic, &copy, (bounds, storage))?
                        .get(argument.index())
                        .and_then(|value| value.as_ref())
                        .map(|value| value.checked_copy(bounds, storage))
                        .transpose()?
                } else {
                    None
                };
                let fallback = match argument.parameter_type() {
                    filament_exact::ValueType::Boolean => Sym::Bool(Term::literal(false)),
                    _ => Sym::Int(Term::int(0)),
                };
                slots.push(Some(Sym::Option {
                    present: Term::literal(value.is_some()),
                    value: Box::new(value.unwrap_or(fallback)),
                }));
            }
            StepRead::Stutter => unreachable!(),
        }
    }
    let (body, count) = predicate.condition();
    if count != slots.len() {
        return Err(FAULT("a checked match conjunct binds each slot"));
    }
    let at = *dense
        .first()
        .ok_or_else(|| FAULT("a match clause has a trace variable"))?;
    let subject = symbolics
        .get(at)
        .ok_or_else(|| FAULT("the first trace variable has a subject"))?;
    let layout = layouts
        .get(at)
        .ok_or_else(|| FAULT("the first trace variable has a layout"))?;
    let copy = StateCopy::hyper(
        step,
        quantifiers
            .first()
            .ok_or_else(|| FAULT("a match clause has a trace variable"))?
            .variable(),
    );
    let views = Views::of(StateRef::Copy(copy));
    Reader::new(
        layout,
        subject,
        clause_name,
        Observation::Current,
        Vec::new(),
        &views,
        slots,
        (bounds, storage),
    )
    .boolean(body.root())
}

/// What the script of one hyper query is encoded from: the request of
/// `encode_hyper_query` after its identity checks, and the query kind.
pub struct HyperScriptRequest<'r, 'a, 'b> {
    /// The checked hyper clause, HP-2.
    pub clause: &'r CheckedHyperClause,
    /// One subject per alias, in `clause.aliases()` order, over one checked
    /// package.
    pub subjects: &'r [ModelSubject<'a>],
    /// One `(parameter, key)` pair per object parameter, in parameter order,
    /// each key an instance of its parameter.
    pub instance: &'r [(String, String)],
    /// The execution context `μ_U` is evaluated under.
    pub ctx: &'r mut EvalContext<'b>,
    /// The encoding limits.
    pub encoding: SmtEncodingLimits,
    /// The query kind.
    pub kind: SmtQueryKind,
}

/// How the body's property is read at a joint position.
enum Property {
    /// `always` over a state predicate: the predicate at the position. It is
    /// the operand and the `holds` atoms under it.
    Predicate(FormulaNodeId, Vec<FormulaNodeId>),
    /// Any other safety body: the monitor not rejecting.
    Monitor(MonitorTable),
}

/// One joint disjunct: the component disjunct of each trace variable, and
/// whether `μ_U` is undefined on it.
struct Joint {
    digits: Vec<usize>,
    keep: Term,
    undefined: Term,
    symbolic: bool,
}

/// Preserve the checked evaluator's ordered three-valued conjunction.
#[implements("FR-315-AC-73")]
fn symbolic_match_result(
    readings: impl IntoIterator<Item = (Term, Term)>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(Term, Term), SmtEncodingRefusal> {
    let mut prefix = Term::truth(true);
    let mut false_decisive = Vec::new();
    let mut undefined_decisive = Vec::new();
    for (value, defined) in readings {
        false_decisive.push(Term::all([
            prefix
                .checked_copy(bounds, storage)
                .map_err(SmtEncodingRefusal::from)?,
            defined
                .checked_copy(bounds, storage)
                .map_err(SmtEncodingRefusal::from)?,
            value
                .checked_copy(bounds, storage)
                .map_err(SmtEncodingRefusal::from)?
                .not(),
        ]));
        undefined_decisive.push(Term::all([
            prefix
                .checked_copy(bounds, storage)
                .map_err(SmtEncodingRefusal::from)?,
            defined
                .checked_copy(bounds, storage)
                .map_err(SmtEncodingRefusal::from)?
                .not(),
        ]));
        prefix = Term::all([prefix, defined, value]);
    }
    Ok((
        Term::any(false_decisive).not(),
        Term::any(undefined_decisive),
    ))
}

#[cfg(test)]
mod symbolic_match_tests {
    use super::symbolic_match_result;
    use crate::smt::script::Term;
    use ix_trace_rs::trace;

    #[trace("TC-900", "FR-315-AC-73")]
    #[test]
    fn symbolic_match_uses_ordered_three_valued_short_circuit() {
        let (bounds, storage) = crate::test_support::context();
        let reading = |value, defined| (Term::truth(value), Term::truth(defined));
        for (readings, expected_keep, expected_undefined) in [
            (
                vec![reading(false, false), reading(false, true)],
                true,
                true,
            ),
            (
                vec![reading(false, true), reading(false, false)],
                false,
                false,
            ),
            (
                vec![reading(true, true), reading(false, true)],
                false,
                false,
            ),
            (vec![reading(true, true), reading(true, true)], true, false),
        ] {
            let (keep, undefined) =
                symbolic_match_result(readings, &bounds, &storage).expect("terms copy");
            assert_eq!(keep, Term::truth(expected_keep));
            assert_eq!(undefined, Term::truth(expected_undefined));
        }
    }
}

/// Encode the query `request.kind` of the HP-2 product `request` names as an
/// SMT-LIB 2 script in the canonical printing (FR-315).
///
/// # Errors
///
/// [`SmtEncodingRefusal`], with the code of FR-315's table, naming the
/// construct and its locus; no script is written.
#[implements("FR-315-AC-69", "FR-315-AC-73")]
pub fn encode_hyper_script(
    request: HyperScriptRequest<'_, '_, '_>,
) -> Result<Vec<u8>, SmtEncodingRefusal> {
    let HyperScriptRequest {
        clause,
        subjects,
        instance,
        ctx,
        encoding,
        kind,
    } = request;
    let limits = &encoding;
    let name = clause.name();
    let first_package = subjects
        .first()
        .ok_or_else(|| FAULT("one subject for each alias"))?
        .simulation
        .input
        .source_package()
        .ok_or_else(|| FAULT("hyper-encoding-reads-source-forms"))?;
    let source_graph = first_package.checked();
    let aliases = clause.identity().aliases();
    let parameter_aliases = source_graph
        .hyper_clauses()
        .iter()
        .find(|candidate| candidate.name() == name)
        .map(|candidate| {
            candidate
                .parameters()
                .iter()
                .map(|parameter| parameter.alias().to_owned())
                .collect::<Vec<String>>()
        })
        .ok_or_else(|| FAULT("source parameter aliases resolve by clause name"))?;

    // A subject FR-120 does not admit is `subject-binding` at its alias.
    let mut systems = Vec::new();
    for (index, alias) in aliases.iter().enumerate() {
        let subject = subjects
            .get(index)
            .ok_or_else(|| FAULT("one subject for each alias"))?;
        let system = ModelSystem::new(subject.simulation.clone(), ctx).map_err(|failure| {
            SmtEncodingRefusal::admission(failure, |_| {
                Refusal::SubjectBinding {
                    alias: Some(alias.as_str().to_owned()),
                }
                .into()
            })
        })?;
        systems.push(system);
    }
    if !source_graph.hyper_is_safety(name).unwrap_or(false) {
        return Err(Refusal::HyperBody {
            clause: name.to_owned(),
        }
        .into());
    }
    if matches!(kind, SmtQueryKind::Unrolling { .. }) {
        return Err(Refusal::QueryKind {
            kind: kind.name(),
            form: "an HP-2 item",
        }
        .into());
    }

    // The subjects of the trace variables, one reading for each alias used.
    let quantifiers = clause.quantifiers();
    let variables = quantifiers.len();
    let (used, dense) = quantifier_alias_slots(clause)?;
    let mut symbolics = Vec::new();
    for slot in &used {
        let system = systems
            .get(*slot)
            .ok_or_else(|| FAULT("a system for each alias"))?;
        symbolics.push(system.symbolic(ctx)?);
    }
    let bounds = ctx.bounds();
    let storage = &ctx.builder().clone();
    let route = (bounds, storage);
    for symbolic in &symbolics {
        check_domains(symbolic, route)?;
    }

    let property = shape(clause.formula());

    // `too-large` for `constants`, over every copy.
    let depth = kind.depth();
    let monitored = property.is_none();
    let mut per_position = u64::from(monitored);
    for at in &dense {
        per_position += fields_of(
            symbolics
                .get(*at)
                .ok_or_else(|| FAULT("a subject reading for each trace variable"))?,
        );
    }
    let symbolic_parameters = dense
        .iter()
        .map(|at| symbolics.get(*at).map_or(0, symbolic_parameter_count))
        .fold(0u64, u64::saturating_add);
    let constants = depth
        .saturating_add(1)
        .saturating_mul(per_position)
        .saturating_add(depth.saturating_mul(symbolic_parameters));
    if constants > limits.max_constants {
        return Err(too_large(
            Measure::Constants,
            constants,
            limits.max_constants,
        ));
    }

    // `field-sort`, `parameter-domain` and `field-domain`, per copy.
    let mut layouts = Vec::new();
    for symbolic in &symbolics {
        layouts.push(StateLayout::of(symbolic, bounds, storage)?);
    }
    // The component applications are built whole: `applications` counts the
    // joint disjuncts `mu_universal` keeps, so no component count refuses
    // before `match-conjunct` is decided.
    let mut apps_of: Vec<Vec<Application<'_, '_>>> = Vec::new();
    for symbolic in &symbolics {
        apps_of.push(applications(symbolic, u64::MAX, route)?);
    }
    let mut firsts = Vec::new();
    for (variable, quantifier) in quantifiers.iter().enumerate() {
        let at = dense[variable];
        let (Some(symbolic), Some(layout), Some(apps)) =
            (symbolics.get(at), layouts.get(at), apps_of.get(at))
        else {
            return Err(FAULT(
                "a reading, layout and applications for each variable",
            ));
        };
        let read = CopyFacts::read(
            (symbolic, layout),
            apps,
            &StateCopy::hyper_failure(0, quantifier.variable()),
            false,
            limits.max_candidates,
            route,
        );
        // A stop ends the encoding here: no later row's refusal replaces it.
        if let Err(
            refusal @ (SmtEncodingRefusal::Refused(Refusal::FieldDomain { .. })
            | SmtEncodingRefusal::Stopped(_)),
        ) = &read
        {
            return Err(refusal.clone());
        }
        firsts.push(read);
    }

    // `match-conjunct`: every tuple of component disjuncts, `μ_U` evaluated
    // on each.
    let mut transitions: Vec<Vec<Option<ModelTransition>>> = Vec::new();
    let mut names: Vec<Vec<String>> = Vec::new();
    for (at, symbolic) in symbolics.iter().enumerate() {
        let mut shown = Vec::new();
        let mut identities = Vec::new();
        for application in &apps_of[at] {
            identities.push(if application.has_symbolic_arguments() {
                None
            } else {
                Some(application.transition(symbolic, route)?)
            });
            shown.push(application.label(symbolic, bounds, storage)?);
        }
        shown.push("stutter".to_owned());
        transitions.push(identities);
        names.push(shown);
    }
    let mut sizes = Vec::new();
    for at in &dense {
        sizes.push(
            names
                .get(*at)
                .ok_or_else(|| FAULT("tuple names for each trace variable"))?
                .len(),
        );
    }
    let universal = clause.mu_universal();
    let package_universal = clause.package_steps().mu_universal();
    let has_universal = !universal.is_empty() || !package_universal.is_empty();
    let mut bindings = Vec::new();
    if parameter_aliases.len() != clause.parameters().len() {
        return Err(FAULT("source and evaluator parameter orders agree"));
    }
    for ((parameter, alias), (_, key)) in clause
        .parameters()
        .iter()
        .zip(&parameter_aliases)
        .zip(instance)
    {
        let slot = clause
            .identity()
            .aliases()
            .iter()
            .position(|candidate| candidate == alias)
            .ok_or_else(|| FAULT("a parameter names an alias of the clause"))?;
        let listed = systems
            .get(slot)
            .ok_or_else(|| FAULT("a system for each alias"))?
            .hyper_bindable(parameter.object(), bounds, storage)
            .map_err(|refusal| match refusal {
                NotSimulated::Stopped(stop) => SmtEncodingRefusal::Stopped(stop),
                _ => FAULT("an instance the identity checks list"),
            })?;
        let bound = listed
            .into_iter()
            .find(|candidate| candidate.key == *key)
            .ok_or_else(|| FAULT("an instance the identity checks list"))?;
        bindings.push(ParameterBinding {
            parameter: parameter.name().to_owned(),
            instance: bound,
        });
    }
    if !has_universal {
        let product = sizes
            .iter()
            .fold(1u64, |total, size| total.saturating_mul(*size as u64));
        if product > limits.max_applications {
            return Err(too_large(
                Measure::Applications,
                product,
                limits.max_applications,
            ));
        }
    }
    let matcher = CheckedStepMatch::new(first_package, clause);
    let mut kept: Vec<Joint> = Vec::new();
    let mut digits = vec![0usize; variables];
    loop {
        let tuple = |digits: &[usize]| -> Vec<String> {
            digits
                .iter()
                .enumerate()
                .filter_map(|(variable, digit)| {
                    names.get(*dense.get(variable)?)?.get(*digit).cloned()
                })
                .collect()
        };
        let refused = |conjunct: usize, digits: &[usize]| -> SmtEncodingRefusal {
            if universal.get(conjunct).is_none() {
                return FAULT("a refused conjunct is a conjunct of mu_universal");
            }
            let site = source_graph
                .hyper_match_site(name, conjunct)
                .unwrap_or_else(|| format!("hyper match {conjunct}"));
            Refusal::MatchConjunct {
                clause: name.to_owned(),
                conjunct,
                site,
                tuple: tuple(digits),
            }
            .into()
        };
        let symbolic_tuple = digits.iter().enumerate().any(|(variable, digit)| {
            let at = dense[variable];
            apps_of
                .get(at)
                .and_then(|applications| applications.get(*digit))
                .is_some_and(Application::has_symbolic_arguments)
        });
        let (keep, undefined) = if !has_universal {
            (Term::truth(true), Term::truth(false))
        } else if symbolic_tuple {
            if universal.is_empty() && !package_universal.is_empty() {
                return Err(Refusal::OutOfFragment {
                    form: "a package hyper match with a symbolic parameter",
                    locus: crate::smt::refusal::ExpressionLocus {
                        clause: name.to_owned(),
                        node: 0,
                        component: Some("match".to_owned()),
                    },
                }
                .into());
            }
            let mut readings = Vec::new();
            for predicate in universal {
                readings.push(symbolic_match_predicate(
                    predicate,
                    0,
                    &digits,
                    &dense,
                    quantifiers,
                    &symbolics,
                    &layouts,
                    &apps_of,
                    bounds,
                    storage,
                    name,
                )?);
            }
            symbolic_match_result(readings, bounds, storage)?
        } else {
            let labels: Vec<StepLabel<'_>> = digits
                .iter()
                .enumerate()
                .map(|(variable, digit)| {
                    let at = dense[variable];
                    match transitions[at].get(*digit).and_then(Option::as_ref) {
                        Some(transition) => StepLabel::Operation(transition),
                        None => StepLabel::Stutter,
                    }
                })
                .collect();
            let reading = matcher.universal(&bindings, &labels, ctx);
            match reading {
                Ok(MatchReading::Holds) => (Term::truth(true), Term::truth(false)),
                Ok(MatchReading::Fails) => (Term::truth(false), Term::truth(false)),
                Ok(MatchReading::Undefined { conjunct, .. }) => {
                    if conjunct >= universal.len() {
                        return Err(FAULT("an undefined conjunct is a conjunct of mu_universal"));
                    }
                    (Term::truth(true), Term::truth(true))
                }
                Ok(MatchReading::Refused {
                    outcome: crate::simulation::model::ClauseOutcome::Allocation { requested, .. },
                    ..
                }) => return Err(SmtEncodingRefusal::Allocation { requested }),
                Ok(MatchReading::Refused { conjunct, .. }) => {
                    return Err(refused(conjunct, &digits))
                }
                Ok(MatchReading::Fault(internal)) => {
                    return Err(SmtEncodingRefusal::Fault(internal))
                }
                Err(stopped) => return Err(refused(stopped.conjunct, &digits)),
            }
        };
        if !keep.is_truth(false) {
            kept.push(Joint {
                digits: digits.clone(),
                keep,
                undefined,
                symbolic: symbolic_tuple,
            });
        }
        // The first variable varies slowest.
        let mut position = variables;
        while let Some(previous) = position.checked_sub(1) {
            position = previous;
            let (Some(digit), Some(size)) = (digits.get_mut(position), sizes.get(position)) else {
                return Err(FAULT("a digit and a size for each trace variable"));
            };
            *digit += 1;
            if *digit < *size {
                break;
            }
            *digit = 0;
        }
        if digits.iter().all(|digit| *digit == 0) {
            break;
        }
    }

    // `too-large` for `applications`, over the joint disjuncts of one step.
    let joint_count = kept.len() as u64;
    if joint_count > limits.max_applications {
        return Err(too_large(
            Measure::Applications,
            joint_count,
            limits.max_applications,
        ));
    }

    // `monitor-atoms` and `monitor-states`.
    let property = match property {
        Some((operand, atoms)) => Property::Predicate(operand, atoms),
        None => Property::Monitor(
            match MonitorTable::over(
                clause.formula(),
                clause.profile(),
                limits.max_monitor_atoms,
                limits.max_monitor_states,
            ) {
                Err(SmtEncodingRefusal::Refused(Refusal::ItemTranslation(_))) => {
                    return Err(FAULT("a safety body translates to a monitor"))
                }
                other => other?,
            },
        ),
    };

    // `candidates`, then `out-of-fragment` of the operations' clauses.
    let mut first_facts = Vec::new();
    let mut pending = None;
    for read in firsts {
        match read {
            Ok(facts) => first_facts.push(facts),
            Err(
                refusal @ SmtEncodingRefusal::Refused(
                    Refusal::OutOfFragment { .. } | Refusal::ExactScalar { .. },
                ),
            ) => {
                pending.get_or_insert(refusal);
            }
            Err(refusal) => return Err(refusal),
        }
    }

    let script = Product {
        bounds,
        storage,
        clause,
        instance,
        kind,
        limits,
        variables: quantifiers
            .iter()
            .map(|quantifier| quantifier.variable())
            .collect(),
        dense,
        symbolics: &symbolics,
        layouts: &layouts,
        apps: &apps_of,
        kept,
        property,
        first_facts,
        pending,
    }
    .script()?;
    Ok(script.render()?)
}

fn quantifier_alias_slots(
    clause: &CheckedHyperClause,
) -> Result<(Vec<usize>, Vec<usize>), SmtEncodingRefusal> {
    let mut used: Vec<usize> = Vec::new();
    let mut dense = Vec::new();
    for quantifier in clause.quantifiers() {
        let slot = clause
            .identity()
            .aliases()
            .iter()
            .position(|alias| *alias == quantifier.model_alias())
            .ok_or_else(|| FAULT("a quantifier names an alias of the clause"))?;
        let at = match used.iter().position(|seen| *seen == slot) {
            Some(at) => at,
            None => {
                used.push(slot);
                used.len() - 1
            }
        };
        dense.push(at);
    }
    Ok((used, dense))
}

/// The fields of the subject's objects, each optional field counted twice:
/// the constants of one copy.
fn fields_of(subject: &SymbolicSubject<'_>) -> u64 {
    subject
        .objects
        .iter()
        .flat_map(|object| &object.fields)
        .map(|field| 1 + u64::from(field.optional))
        .sum()
}

/// The operand and `holds` atoms of a body that is `always` over a state
/// predicate: constants, `holds` atoms and the Boolean connectives, with no
/// temporal operator under the `always`.
fn shape(body: &CheckedFormula) -> Option<(FormulaNodeId, Vec<FormulaNodeId>)> {
    let nodes = body.nodes();
    let FormulaNode::Unary {
        operator: UnaryTemporal::Always,
        interval: None,
        operand,
    } = nodes.get(body.root().index())?
    else {
        return None;
    };
    let mut atoms = BTreeSet::new();
    let mut pending = vec![*operand];
    while let Some(id) = pending.pop() {
        match nodes.get(id.index())? {
            FormulaNode::Constant(_) => {}
            FormulaNode::Holds => {
                atoms.insert(id.index());
            }
            FormulaNode::Not(only) => pending.push(*only),
            FormulaNode::And(left, right)
            | FormulaNode::Or(left, right)
            | FormulaNode::Implies(left, right) => pending.extend([*left, *right]),
            _ => return None,
        }
    }
    let atoms = atoms
        .into_iter()
        .map(|index| body.node_id(index))
        .collect::<Option<Vec<_>>>()?;
    Some((*operand, atoms))
}

/// One query under construction.
struct Product<'q, 'a> {
    clause: &'q CheckedHyperClause,
    instance: &'q [(String, String)],
    kind: SmtQueryKind,
    limits: &'q SmtEncodingLimits,
    /// The trace variables in quantifier order.
    variables: Vec<&'q str>,
    /// For each trace variable, the index of its subject's reading.
    dense: Vec<usize>,
    symbolics: &'q [SymbolicSubject<'a>],
    layouts: &'q [StateLayout],
    apps: &'q [Vec<Application<'q, 'a>>],
    kept: Vec<Joint>,
    property: Property,
    /// The facts of each trace variable's copy 0.
    first_facts: Vec<CopyFacts>,
    /// An `out-of-fragment` refusal of an operation's clause, kept until the
    /// atoms are known to break no invariant.
    pending: Option<SmtEncodingRefusal>,
    bounds: &'q Bounds,
    storage: &'q StorageBudget,
}

impl<'q> Product<'q, '_> {
    /// The limits and storage the query's terms are built under.
    fn route(&self) -> (&'q Bounds, &'q StorageBudget) {
        (self.bounds, self.storage)
    }

    fn monitor(&self) -> Option<&MonitorTable> {
        match &self.property {
            Property::Monitor(table) => Some(table),
            Property::Predicate(..) => None,
        }
    }

    /// The reading index of trace variable `variable`'s subject.
    fn at(&self, variable: usize) -> Result<usize, SmtEncodingRefusal> {
        self.dense
            .get(variable)
            .copied()
            .ok_or_else(|| FAULT("a trace variable has a subject reading"))
    }

    fn symbolic(&self, variable: usize) -> Result<&SymbolicSubject<'_>, SmtEncodingRefusal> {
        self.symbolics
            .get(self.at(variable)?)
            .ok_or_else(|| FAULT("a subject reading for each trace variable"))
    }

    /// Re-lower a source-checked symbolic match against this joint step's
    /// parameter symbols rather than reusing the step-zero terms.
    fn symbolic_match_terms(
        &self,
        digits: &[usize],
        step: u64,
    ) -> Result<(Term, Term), SmtEncodingRefusal> {
        let mut readings = Vec::new();
        for predicate in self.clause.mu_universal() {
            readings.push(symbolic_match_predicate(
                predicate,
                step,
                digits,
                &self.dense,
                self.clause.quantifiers(),
                self.symbolics,
                self.layouts,
                self.apps,
                self.bounds,
                self.storage,
                self.clause.name(),
            )?);
        }
        symbolic_match_result(readings, self.bounds, self.storage)
    }

    fn layout(&self, variable: usize) -> Result<&StateLayout, SmtEncodingRefusal> {
        self.layouts
            .get(self.at(variable)?)
            .ok_or_else(|| FAULT("a layout for each trace variable"))
    }

    fn applications(&self, variable: usize) -> Result<&[Application<'_, '_>], SmtEncodingRefusal> {
        self.apps
            .get(self.at(variable)?)
            .map(Vec::as_slice)
            .ok_or_else(|| FAULT("applications for each trace variable"))
    }

    fn copy(&self, position: u64, variable: usize) -> StateCopy {
        StateCopy::hyper(position, self.variables[variable])
    }

    /// Every `holds` node of the body.
    fn holds(&self) -> Vec<FormulaNodeId> {
        let body = self.clause.formula();
        body.nodes()
            .iter()
            .enumerate()
            .filter(|(_, node)| matches!(node, FormulaNode::Holds))
            .filter_map(|(index, _)| body.node_id(index))
            .collect()
    }

    /// The value and definedness of `atom` at joint position `position`,
    /// read symbolically: slot (`t`, `p`) is the layout object of the key the
    /// instance holds for `p` in `t`'s subject, and each model read is read
    /// in the copy of the component `component_reads` records for it.
    fn atom(&self, atom: FormulaNodeId, position: u64) -> Result<(Term, Term), SmtEncodingRefusal> {
        let clause = self.clause;
        let graph = self.symbolic(0)?.package.checked();
        let (condition, slots) = graph
            .hyper_condition(clause.name(), atom.index())
            .ok_or_else(|| FAULT("a holds atom has a condition"))?;
        let reads = graph
            .hyper_clauses()
            .iter()
            .find(|candidate| candidate.name() == clause.name())
            .and_then(|candidate| candidate.condition(atom))
            .map(|condition| condition.components())
            .ok_or_else(|| FAULT("a holds atom has component reads"))?;
        if slots != clause.atom_slots().len() {
            return Err(FAULT("a condition binds one value for each atom slot"));
        }
        let mut bound = Vec::new();
        for slot in clause.atom_slots() {
            let at = *self
                .dense
                .get(slot.trace())
                .ok_or_else(|| FAULT("an atom slot names a trace variable"))?;
            bound.push(Some(Sym::Object(self.object(at, slot.parameter())?)));
        }
        let site = match &condition.location().origin {
            Origin::TypeDeclaration { name } => name.clone(),
            _ => clause.name().to_owned(),
        };
        let states: Vec<StateRef> = (0..self.variables.len())
            .map(|variable| StateRef::Copy(self.copy(position, variable)))
            .collect();
        let views = Views::of(states[0].clone());
        Reader::new(
            self.layout(0)?,
            self.symbolic(0)?,
            &site,
            Observation::Current,
            Vec::new(),
            &views,
            bound,
            self.route(),
        )
        .in_components(Components {
            layouts: (0..self.variables.len())
                .map(|variable| Ok((self.layout(variable)?, self.symbolic(variable)?)))
                .collect::<Result<Vec<_>, SmtEncodingRefusal>>()?,
            states,
            reads,
            variables: self
                .variables
                .iter()
                .map(|name| (*name).to_owned())
                .collect(),
        })
        .boolean(condition)
    }

    /// The layout object of the subject at `at` that the instance binds
    /// parameter `parameter` to.
    fn object(&self, at: usize, parameter: usize) -> Result<usize, SmtEncodingRefusal> {
        let declared = self
            .clause
            .parameters()
            .get(parameter)
            .ok_or_else(|| FAULT("an atom slot names a parameter"))?;
        let key = self
            .instance_key(declared.name())
            .ok_or_else(|| FAULT("the instance binds every parameter"))?;
        self.symbolics
            .get(at)
            .ok_or_else(|| FAULT("a subject reading for each atom slot"))?
            .objects
            .iter()
            .position(|object| object.key == key)
            .ok_or_else(|| FAULT("an instance key names an object of the layout"))
    }

    fn instance_key(&self, parameter: &str) -> Option<&str> {
        self.instance
            .iter()
            .find(|(name, _)| name == parameter)
            .map(|(_, key)| key.as_str())
    }

    #[implements("FR-315-AC-69", "FR-315-AC-73")]
    fn script(&self) -> Result<Script, SmtEncodingRefusal> {
        let depth = self.kind.depth();
        let variables = self.variables.len();
        // An atom that breaks an invariant is a fault however many other
        // constructs of the stage are refused.
        let mut refused = self.pending.clone();
        if let Some(SmtEncodingRefusal::Allocation { requested }) = &refused {
            return Err(SmtEncodingRefusal::Allocation {
                requested: *requested,
            });
        }
        for atom in self.holds() {
            match self.atom(atom, 0) {
                Err(
                    fault @ (SmtEncodingRefusal::Fault(_)
                    | SmtEncodingRefusal::Allocation { .. }
                    | SmtEncodingRefusal::Stopped(_)),
                ) => return Err(fault),
                Err(refusal) => {
                    refused.get_or_insert(refusal);
                }
                Ok(_) => {}
            }
        }
        if let Some(refusal) = refused {
            return Err(refusal);
        }

        // The joint steps.
        let (bounds, storage) = self.route();
        let mut joint: Vec<Vec<Term>> = Vec::new();
        let mut joint_undefined: Vec<Vec<Term>> = Vec::new();
        for step in 0..depth {
            let mut components = Vec::new();
            for variable in 0..variables {
                let relation = StepRelation::build(
                    self.symbolic(variable)?,
                    self.layout(variable)?,
                    self.applications(variable)?,
                    (&self.copy(step, variable), &self.copy(step + 1, variable)),
                    true,
                    self.route(),
                )?;
                components.push(Term::copies(relation.disjuncts(), bounds, storage)?);
            }
            let mut tuples = Vec::new();
            let mut undefined = Vec::new();
            for tuple in &self.kept {
                let mut parts = Vec::new();
                for (variable, digit) in tuple.digits.iter().enumerate() {
                    let disjunct = components
                        .get(variable)
                        .and_then(|disjuncts| disjuncts.get(*digit))
                        .ok_or_else(|| FAULT("a kept tuple names a component disjunct"))?;
                    parts.push(disjunct.checked_copy(bounds, storage)?);
                }
                let (keep, is_undefined) = if tuple.symbolic {
                    self.symbolic_match_terms(&tuple.digits, step)?
                } else {
                    (
                        tuple
                            .keep
                            .checked_copy(bounds, storage)
                            .map_err(SmtEncodingRefusal::from)?,
                        tuple
                            .undefined
                            .checked_copy(bounds, storage)
                            .map_err(SmtEncodingRefusal::from)?,
                    )
                };
                parts.push(keep.checked_copy(bounds, storage)?);
                undefined.push(is_undefined);
                tuples.push(Term::all(parts, bounds, storage)?);
            }
            joint.push(tuples);
            joint_undefined.push(undefined);
        }
        let mut first_facts = Vec::new();
        for facts in &self.first_facts {
            first_facts.push(facts.checked_copy(bounds, storage)?);
        }
        let mut facts = vec![first_facts];
        for position in 1..=depth {
            let mut at_position = Vec::new();
            for variable in 0..variables {
                at_position.push(CopyFacts::read(
                    (self.symbolic(variable)?, self.layout(variable)?),
                    self.applications(variable)?,
                    &StateCopy::hyper_failure(
                        position,
                        self.variables
                            .get(variable)
                            .ok_or_else(|| FAULT("a name for each trace variable"))?,
                    ),
                    false,
                    self.limits.max_candidates,
                    self.route(),
                )?);
            }
            facts.push(at_position);
        }

        let symbolic = (0..variables)
            .any(|variable| self.symbolic(variable).is_ok_and(has_symbolic_parameters));
        let mut script = if symbolic {
            Script::with_lia(self.limits.max_script_bytes, storage)?
        } else {
            Script::with_max_bytes(self.limits.max_script_bytes, storage)?
        };
        for position in 0..=depth {
            for variable in 0..variables {
                let copy = self.copy(position, variable);
                self.layout(variable)?.declare(
                    &self.copy(position, variable),
                    &mut script,
                    bounds,
                    storage,
                )?;
            }
            if self.monitor().is_some() {
                script.declare(&format!("m{position}"), Sort::Int)?;
            }
            for variable in 0..variables {
                let copy = self.copy(position, variable);
                if position < depth {
                    declare_parameters(self.symbolic(variable)?, &copy, &mut script, self.route())?;
                }
            }
            self.check_size(&script)?;
        }
        for position in 0..=depth {
            for variable in 0..variables {
                let copy = self.copy(position, variable);
                for range in self.layout(variable)?.ranges(&copy, bounds, storage)? {
                    script.assert(&range, bounds, storage)?;
                }
                if position < depth {
                    for range in parameter_ranges(self.symbolic(variable)?, &copy, self.route())? {
                        script.assert(&range, bounds, storage)?;
                    }
                }
            }
            if let Some(table) = self.monitor() {
                let range = monitor_constant(position, bounds, storage)?.within(
                    &Integer::zero(),
                    &Integer::from(table.states().saturating_sub(1)),
                    bounds,
                    storage,
                )?;
                script.assert(&range, bounds, storage)?;
            }
            self.check_size(&script)?;
        }
        if self.kind.starts_initial() {
            for variable in 0..variables {
                let initial = self.layout(variable)?.initial(
                    &self.copy(0, variable),
                    self.symbolic(variable)?,
                    bounds,
                    storage,
                )?;
                script.assert(&initial, bounds, storage)?;
            }
        }
        if matches!(self.kind, SmtQueryKind::InductionStep { .. }) {
            self.check_pairs(depth)?;
        }
        for step in &joint {
            let any = Term::any(Term::copies(step, bounds, storage)?, bounds, storage)?;
            script.assert(&any, bounds, storage)?;
            self.check_size(&script)?;
        }
        if let Some(table) = self.monitor() {
            self.assert_monitor(table, &mut script)?;
        }
        if matches!(self.kind, SmtQueryKind::InductionStep { .. }) {
            self.assert_distinct(&mut script, &joint, &joint_undefined)?;
            for position in 0..depth {
                let mut parts = Disjuncts::new(self.limits.max_script_bytes, self.route())?;
                for disjunct in self.disjuncts_at(position, &facts, &joint, &joint_undefined)? {
                    if !disjunct.is_truth(false) {
                        parts.push(&Term::not(disjunct, bounds, storage)?)?;
                    }
                }
                script.assert_joined("and", &parts.parts, "true")?;
                self.check_size(&script)?;
            }
        }
        let positions = if matches!(self.kind, SmtQueryKind::InductionStep { .. }) {
            depth..=depth
        } else {
            0..=depth
        };
        let mut parts = Disjuncts::new(self.limits.max_script_bytes, self.route())?;
        for position in positions {
            for disjunct in self.disjuncts_at(position, &facts, &joint, &joint_undefined)? {
                parts.push(&disjunct)?;
            }
        }
        script.assert_joined("or", &parts.parts, "false")?;
        self.check_size(&script)?;
        if script.closing_command_exceeded() {
            return Err(script_bytes(
                self.limits.max_script_bytes.saturating_add(1),
                self.limits.max_script_bytes,
            ));
        }
        Ok(script)
    }

    fn check_size(&self, script: &Script) -> Result<(), SmtEncodingRefusal> {
        if script.exceeded() {
            Err(script_bytes(
                self.limits.max_script_bytes.saturating_add(1),
                self.limits.max_script_bytes,
            ))
        } else {
            Ok(())
        }
    }

    /// Every distinctness assertion is at least `(assert (not x))\n`, so the
    /// pairs alone can pass the limit long before any is built.
    fn check_pairs(&self, depth: u64) -> Result<(), SmtEncodingRefusal> {
        let pairs = u128::from(depth) * u128::from(depth.saturating_add(1)) / 2;
        if pairs.saturating_mul(16) > u128::from(self.limits.max_script_bytes) {
            return Err(script_bytes(
                self.limits.max_script_bytes.saturating_add(1),
                self.limits.max_script_bytes,
            ));
        }
        Ok(())
    }

    /// The monitor's implications, position by position.
    fn assert_monitor(
        &self,
        table: &MonitorTable,
        script: &mut Script,
    ) -> Result<(), SmtEncodingRefusal> {
        let depth = self.kind.depth();
        for position in 0..=depth {
            let mut letter = Vec::new();
            for atom in table.atoms() {
                letter.push(self.atom(*atom, position)?.0);
            }
            for step in table.moves() {
                let reads = letter_term(step.letter, &letter, self.route())?;
                let reached = monitor_constant(position, self.bounds, self.storage)?.equal(
                    Term::int(
                        i64::try_from(step.to).map_err(|_| FAULT("a monitor state index"))?,
                        self.bounds,
                        self.storage,
                    )?,
                    self.bounds,
                    self.storage,
                )?;
                let condition = if position == 0 {
                    if !self.kind.starts_initial() || step.from != table.initial() {
                        continue;
                    }
                    reads
                } else {
                    let before = monitor_constant(position - 1, self.bounds, self.storage)?.equal(
                        Term::int(
                            i64::try_from(step.from).map_err(|_| FAULT("a monitor state index"))?,
                            self.bounds,
                            self.storage,
                        )?,
                        self.bounds,
                        self.storage,
                    )?;
                    Term::all([before, reads], self.bounds, self.storage)?
                };
                script.assert(
                    &condition.implies(reached, self.bounds, self.storage)?,
                    self.bounds,
                    self.storage,
                )?;
            }
            self.check_size(script)?;
        }
        Ok(())
    }

    /// The joint states at positions `0..=depth` are pairwise distinct: one
    /// assertion per pair `(j, k)`, `j < k`, `(not (and Q1 ... Qn))` with the
    /// field equalities of copy `k` with copy `j` of each trace variable in
    /// quantifier order, then the monitor states'.
    ///
    /// An undefined `match` is a failure of the step into a position, not of
    /// the state it reaches, so the last step may return to an earlier state
    /// when its `match` is undefined: each pair ending at `depth` reads
    /// `(or (not (and ...)) U1 ... Um)` over those joint disjuncts.
    fn assert_distinct(
        &self,
        script: &mut Script,
        joint: &[Vec<Term>],
        joint_undefined: &[Vec<Term>],
    ) -> Result<(), SmtEncodingRefusal> {
        let depth = self.kind.depth();
        self.check_pairs(depth)?;
        for left in 0..=depth {
            for right in left + 1..=depth {
                let mut agreements = Vec::new();
                for variable in 0..self.variables.len() {
                    agreements.extend(self.layout(variable)?.agreements(
                        &self.copy(right, variable),
                        &self.copy(left, variable),
                        self.bounds,
                        self.storage,
                    )?);
                }
                if self.monitor().is_some() {
                    agreements.push(monitor_constant(right, self.bounds, self.storage)?.equal(
                        monitor_constant(left, self.bounds, self.storage)?,
                        self.bounds,
                        self.storage,
                    )?);
                }
                let mut distinct = ChargedTerms::new(self.storage)?;
                distinct.push(Term::not(
                    Term::all(agreements, self.bounds, self.storage)?,
                    self.bounds,
                    self.storage,
                )?)?;
                if right == depth {
                    distinct.extend(self.undefined_steps_into(depth, joint)?)?;
                }
                script.assert(
                    &Term::any(distinct, self.bounds, self.storage)?,
                    self.bounds,
                    self.storage,
                )?;
                self.check_size(script)?;
            }
        }
        Ok(())
    }

    /// The disjuncts of the negated property at `position`: the violation,
    /// the atoms' definedness failures, the operations' precondition and
    /// postcondition failures of each trace variable's copy, and the
    /// undefined-match failures of the step into the position.
    fn disjuncts_at(
        &self,
        position: u64,
        facts: &[Vec<CopyFacts>],
        joint: &[Vec<Term>],
        joint_undefined: &[Vec<Term>],
    ) -> Result<ChargedTerms, SmtEncodingRefusal> {
        let mut disjuncts = ChargedTerms::new(self.storage)?;
        let mut definedness = ChargedTerms::new(self.storage)?;
        match &self.property {
            Property::Predicate(operand, atoms) => {
                let mut values = BTreeMap::new();
                for atom in atoms {
                    let (value, defined) = self.atom(*atom, position)?;
                    values.insert(atom.index(), value);
                    definedness.push(Term::not(defined, self.bounds, self.storage)?)?;
                }
                disjuncts.push(Term::not(
                    self.predicate(*operand, &values)?,
                    self.bounds,
                    self.storage,
                )?)?;
            }
            Property::Monitor(table) => {
                if let Some(rejecting) = table.rejecting() {
                    disjuncts.push(
                        monitor_constant(position, self.bounds, self.storage)?.equal(
                            Term::int(
                                i64::try_from(rejecting)
                                    .map_err(|_| FAULT("a monitor state index"))?,
                                self.bounds,
                                self.storage,
                            )?,
                            self.bounds,
                            self.storage,
                        )?,
                    )?;
                }
                for atom in table.atoms() {
                    definedness.push(Term::not(
                        self.atom(*atom, position)?.1,
                        self.bounds,
                        self.storage,
                    )?)?;
                }
            }
        }
        disjuncts.extend(definedness)?;
        for copy in facts
            .get(usize::try_from(position).unwrap_or(usize::MAX))
            .into_iter()
            .flatten()
        {
            disjuncts.extend(Term::copies(
                copy.precondition_failures()
                    .iter()
                    .chain(copy.postcondition_failures()),
                self.bounds,
                self.storage,
            )?)?;
        }
        disjuncts.extend(self.undefined_steps_into(position, joint)?)?;
        Ok(disjuncts)
    }

    /// The joint disjuncts with an undefined `match` of the step into
    /// `position`; none into position 0.
    fn undefined_steps_into(
        &self,
        position: u64,
        joint: &[Vec<Term>],
        joint_undefined: &[Vec<Term>],
    ) -> Result<ChargedTerms, SmtEncodingRefusal> {
        let mut failures = ChargedTerms::new(self.storage)?;
        if let Some(step) = position.checked_sub(1) {
            let terms = joint
                .get(usize::try_from(step).unwrap_or(usize::MAX))
                .ok_or_else(|| FAULT("a joint step before each position"))?;
            let undefined = joint_undefined
                .get(usize::try_from(step).unwrap_or(usize::MAX))
                .ok_or_else(|| FAULT("undefined matches for each joint step"))?;
            for (term, is_undefined) in terms.iter().zip(undefined) {
                if !is_undefined.is_truth(false) {
                    failures.push(Term::all(
                        [
                            term.checked_copy(self.bounds, self.storage)?,
                            is_undefined.checked_copy(self.bounds, self.storage)?,
                        ],
                        self.bounds,
                        self.storage,
                    )?)?;
                }
            }
        }
        Ok(failures)
    }

    /// The state predicate `operand` over the atoms' values.
    fn predicate(
        &self,
        operand: FormulaNodeId,
        atoms: &BTreeMap<usize, Term>,
    ) -> Result<Term, SmtEncodingRefusal> {
        let nodes = self.clause.formula().nodes();
        let mut values: Vec<Option<Term>> =
            std::iter::repeat_with(|| None).take(nodes.len()).collect();
        // The arena puts an operator before its operands, so one pass from
        // the end reaches every operand before its operator.
        for index in (operand.index()..nodes.len()).rev() {
            let value = |at: FormulaNodeId| -> Result<Option<Term>, Stop> {
                values
                    .get(at.index())
                    .and_then(Option::as_ref)
                    .map(|term| term.checked_copy(self.bounds, self.storage))
                    .transpose()
            };
            let term = match &nodes[index] {
                FormulaNode::Constant(constant) => Some(Term::literal(*constant)),
                FormulaNode::Holds => atoms
                    .get(&index)
                    .map(|term| term.checked_copy(self.bounds, self.storage))
                    .transpose()?,
                FormulaNode::Not(only) => match value(*only)? {
                    Some(value) => Some(Term::not(value, self.bounds, self.storage)?),
                    None => None,
                },
                FormulaNode::And(left, right) => match (value(*left)?, value(*right)?) {
                    (Some(left), Some(right)) => {
                        Some(Term::all([left, right], self.bounds, self.storage)?)
                    }
                    _ => None,
                },
                FormulaNode::Or(left, right) => match (value(*left)?, value(*right)?) {
                    (Some(left), Some(right)) => {
                        Some(Term::any([left, right], self.bounds, self.storage)?)
                    }
                    _ => None,
                },
                FormulaNode::Implies(left, right) => match (value(*left)?, value(*right)?) {
                    (Some(left), Some(right)) => {
                        Some(left.implies(right, self.bounds, self.storage)?)
                    }
                    _ => None,
                },
                _ => None,
            };
            values[index] = term;
        }
        values
            .get_mut(operand.index())
            .and_then(Option::take)
            .ok_or_else(|| FAULT("a state predicate reads only atoms and connectives"))
    }
}
