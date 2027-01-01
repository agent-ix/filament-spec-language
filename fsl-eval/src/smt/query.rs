// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315: `encode_smt_query`, the proof query of a temporal item over a
//! model subject in canonical SMT-LIB 2.
//!
//! The script is, in order: `(set-logic QF_LIA)`; the `declare-const`
//! commands position by position (a copy's constants in ascending (object,
//! field) order, then `m<i>`, then `h<i>`); the range assertions; for
//! `Unrolling` and `InductionBase` the initial-state predicate on copy 0, then
//! `(not h0)` for a finite behaviour; one step assertion per step; the
//! monitor implications; for `InductionStep` the pairwise distinctness and the
//! property assertions at the positions before the last; the negated property;
//! `(check-sat)`.
//!
//! Under infinite-trace the step relation has the proof-query stutter and
//! no copy is cut short. Under event-position false-extension `h<i>` marks the
//! positions past the end of a finite behaviour, which closes only at a
//! terminal copy, and every atom reads false there.

use std::collections::HashSet;

use filament_checked::model::observation::Observation;
use filament_checked::model::temporal::Activation;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::model::temporal::TemporalProfile;
use filament_checked::CheckedNode;
use filament_exact::{
    length_amount, Bounds, Integer, Needed, PhysicalStop, Stop, StorageBudget, StorageLease,
};
use filament_semantic_value::fairness::PropertyForm;
use fsl_package_read::source_read::PackageTerminalDeclaration;
use ix_trace_rs::implements;

use crate::automaton::{bounded_shape, closure_shape, invariant_atom, BoundedKind};
use crate::context::EvalContext;
use crate::model_subject::ModelSubject;
use crate::simulation::model::{ModelSystem, SymbolicSubject};
use crate::simulation::ExpansionFailure;
use crate::smt::exact_model::{ExactModelFootprint, ExactModelQuery};
use crate::smt::exact_tuple::ExactBindings;
use crate::smt::expression::{Reader, Sym, Views};
use crate::smt::layout::{StateCopy, StateLayout, StateRef};
use crate::smt::monitor::MonitorTable;
use crate::smt::relation::{
    applications, check_domains, conforming_objects, count_applications, declare_parameters,
    has_symbolic_parameters, parameter_ranges, symbolic_parameter_count, Application, CopyFacts,
    StepRelation,
};
use crate::smt::script::{ChargedText, Script, Sort, Term};
use crate::smt::SmtEncodingLimits;
use crate::smt::{Measure, Refusal, SmtEncodingRefusal, SmtQueryKind};

// A known false object settles the conjunction even if another object's
// reading is undefined (FR-124). The empty conjunction is true and defined.
fn terminal_conjunction(
    readings: impl IntoIterator<Item = (Term, Term)>,
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<(Term, Term), Stop> {
    let mut holds = Vec::new();
    let mut defined = Vec::new();
    let mut false_objects = Vec::new();
    for (value, definition) in readings {
        false_objects.push(Term::all(
            [
                definition.checked_copy(bounds, storage)?,
                Term::not(value.checked_copy(bounds, storage)?, bounds, storage)?,
            ],
            bounds,
            storage,
        )?);
        holds.push(value);
        defined.push(definition);
    }
    Ok((
        Term::all(holds, bounds, storage)?,
        Term::any(
            [
                Term::any(false_objects, bounds, storage)?,
                Term::all(defined, bounds, storage)?,
            ],
            bounds,
            storage,
        )?,
    ))
}

#[cfg(test)]
mod terminal_tests {
    use super::{terminal_conjunction, Term};
    use ix_trace_rs::trace;

    #[trace("TC-519", "FR-124-AC-8", "FR-124-AC-10")]
    #[test]
    fn terminal_when_smt_conjunction_uses_the_three_valued_truth_table() {
        for (readings, expected) in [
            (vec![], Some(true)),
            (vec![Some(true), Some(true)], Some(true)),
            (vec![Some(true), Some(false)], Some(false)),
            (vec![Some(false), Some(true)], Some(false)),
            (vec![Some(false), Some(false)], Some(false)),
            (vec![None, Some(false)], Some(false)),
            (vec![Some(false), None], Some(false)),
            (vec![None, Some(true)], None),
            (vec![Some(true), None], None),
            (vec![None, None], None),
        ] {
            // An undefined reading's SMT value is unconstrained; either
            // value must give the same semantic conjunction.
            for undefined_value in [false, true] {
                let encoded = readings.iter().map(|reading| {
                    (
                        Term::truth(reading.unwrap_or(undefined_value)),
                        Term::truth(reading.is_some()),
                    )
                });
                let (bounds, storage) = crate::test_support::context();
                let (value, defined) =
                    terminal_conjunction(encoded, (&bounds, &storage)).expect("the fixture copies");
                assert_eq!(defined, Term::truth(expected.is_some()), "{readings:?}");
                if let Some(expected) = expected {
                    assert_eq!(value, Term::truth(expected), "{readings:?}");
                }
            }
        }
    }
}

/// What a proof query is about (FR-315 Inputs).
#[derive(Clone, Copy)]
pub enum SmtItem<'a> {
    /// A checked temporal clause with its property form (FR-123).
    Clause(&'a CheckedTemporalClause),
    /// FR-124's deadlock-freedom item.
    DeadlockFreedom,
}

/// How an item's property is read at a position.
enum Property {
    /// TP-1: the state predicate of the one atom.
    Invariant(FormulaNodeId),
    /// TP-2: bounded `on origin`, or AC-36's guarded bounded `on each`.
    Bounded(BoundedKind, u64, FormulaNodeId),
    /// TP-3: the monitor not rejecting.
    Monitor { table: MonitorTable, indexed: bool },
    /// FR-124: `always holds(not deadlocked)`.
    Deadlock,
}

/// What reading an item's atoms needs: the clause node that holds the atoms'
/// conditions and the objects its instances bind.
struct Atoms<'q, 'a> {
    node: &'q CheckedTemporalClauseNode,
    clause: &'q str,
    layout: &'q StateLayout,
    subject: &'q SymbolicSubject<'a>,
    instances: Vec<usize>,
    bounds: &'q Bounds,
    storage: &'q StorageBudget,
}

impl Atoms<'_, '_> {
    /// The value and definedness of `atom` for `instance` at `copy`.
    fn read(
        &self,
        atom: FormulaNodeId,
        instance: usize,
        copy: &StateCopy,
        exact: Option<(&mut ExactBindings, Option<&mut ExactModelFootprint>)>,
    ) -> Result<(Term, Term), SmtEncodingRefusal> {
        let (condition, _): (CheckedNode<'_>, usize) = self
            .node
            .conditions()
            .get(&atom.index())
            .map(|(body, slots)| (body.root(), *slots))
            .ok_or(SmtEncodingRefusal::fault("an atom with no condition"))?;
        let views = Views::of(StateRef::Copy(copy.clone()));
        let mut reader = Reader::new(
            self.layout,
            self.subject,
            self.clause,
            Observation::Current,
            Vec::new(),
            &views,
            vec![Some(Sym::Object(self.instances[instance]))],
            (self.bounds, self.storage),
        );
        match exact {
            Some((bindings, footprint)) => reader
                .with_exact_model(bindings, footprint)
                .boolean(condition),
            None => reader.boolean(condition),
        }
    }

    fn guard(&self, instance: usize, copy: &StateCopy) -> Result<(Term, Term), SmtEncodingRefusal> {
        let (guard, _) = self.node.guard().ok_or_else(|| {
            SmtEncodingRefusal::fault("a guarded activation has its checked condition")
        })?;
        let guard = guard.root();
        let trigger_type = self
            .node
            .clause()
            .trigger()
            .map(|(_, value_type)| value_type)
            .and_then(|value_type| match value_type {
                filament_exact::ValueType::Reference(reference) => Some(reference.clone()),
                _ => None,
            })
            .ok_or_else(|| {
                SmtEncodingRefusal::fault("a guarded activation has a reference trigger")
            })?;
        let over = *self.instances.get(instance).ok_or_else(|| {
            SmtEncodingRefusal::fault("a guarded activation's clause has an instance")
        })?;
        let (bounds, storage) = (self.bounds, self.storage);
        let trigger = if self.subject.types.conforms(
            &self.subject.objects[over].type_id,
            &trigger_type,
            bounds,
            storage,
        )? {
            over
        } else {
            let triggers = conforming_objects(self.subject, &trigger_type, bounds, storage)?;
            let [trigger] = triggers.as_slice() else {
                return Err(Refusal::SeveralInstances {
                    count: triggers.len(),
                }
                .into());
            };
            *trigger
        };
        let views = Views::of(StateRef::Copy(copy.clone()));
        Reader::new(
            self.layout,
            self.subject,
            self.clause,
            Observation::Current,
            Vec::new(),
            &views,
            vec![Some(Sym::Object(over)), Some(Sym::Object(trigger))],
            (bounds, storage),
        )
        .boolean(guard)
    }
}

pub(super) fn too_large(measure: Measure, value: u64, limit: u64) -> SmtEncodingRefusal {
    Refusal::TooLarge {
        measure,
        value,
        limit,
        setting: measure.setting(),
    }
    .into()
}

pub(super) fn script_bytes(value: u64, limit: u64) -> SmtEncodingRefusal {
    too_large(Measure::ScriptBytes, value, limit)
}

pub(super) fn monitor_constant(
    position: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Term, Stop> {
    Term::constant(format!("m{position}"), bounds, storage)
}

fn ended_constant(position: u64, bounds: &Bounds, storage: &StorageBudget) -> Result<Term, Stop> {
    Term::constant(format!("h{position}"), bounds, storage)
}

/// The literals of `letter` over `terms`: each atom's term when its bit is
/// set, its negation otherwise.
pub(super) fn letter_term(
    letter: u64,
    terms: &[Term],
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<Term, Stop> {
    let mut literals = Vec::new();
    for (index, term) in terms.iter().enumerate() {
        let term = term.checked_copy(bounds, storage)?;
        literals.push(if letter >> index & 1 == 1 {
            term
        } else {
            Term::not(term, bounds, storage)?
        });
    }
    Term::all(literals, bounds, storage)
}

/// The printed disjuncts of one disjunction, each equal to an earlier one
/// printed once, stopping at the first byte past the script limit. Both
/// copies of each text are reserved from the caller's storage.
pub(super) struct Disjuncts<'r> {
    pub(super) parts: Vec<ChargedText>,
    seen: HashSet<String>,
    bytes: usize,
    max_bytes: u64,
    held: StorageLease,
    bounds: &'r Bounds,
    storage: &'r StorageBudget,
    exact: bool,
}

impl<'r> Disjuncts<'r> {
    pub(super) fn new(
        max_bytes: u64,
        (bounds, storage): (&'r Bounds, &'r StorageBudget),
    ) -> Result<Self, Stop> {
        Ok(Self {
            parts: Vec::new(),
            seen: HashSet::new(),
            bytes: 0,
            max_bytes,
            held: storage.reserve(0)?,
            bounds,
            storage,
            exact: false,
        })
    }

    fn exact(mut self, enabled: bool) -> Self {
        self.exact = enabled;
        self
    }

    pub(super) fn push(&mut self, term: &Term) -> Result<(), SmtEncodingRefusal> {
        // A construct that cannot fail contributes no term.
        if term.is_truth(false) {
            return Ok(());
        }
        let text = if self.exact {
            let (text, held) = term
                .bounded_text(self.max_bytes, self.bounds, self.storage)?
                .ok_or_else(|| script_bytes(self.max_bytes.saturating_add(1), self.max_bytes))?;
            ChargedText::from_parts(text, held)
        } else {
            term.text(self.bounds, self.storage)?
        };
        if self.seen.contains(text.as_str()) {
            return Ok(());
        }
        self.bytes = self.bytes.saturating_add(text.len() + 1);
        if u64::try_from(self.bytes).unwrap_or(u64::MAX) > self.max_bytes {
            return Err(script_bytes(
                self.max_bytes.saturating_add(1),
                self.max_bytes,
            ));
        }
        self.held
            .resize(length_amount(self.bytes).saturating_mul(2))?;
        self.seen.insert(text.to_string());
        self.parts.push(text);
        Ok(())
    }
}

/// Encode the proof query `kind` of `item` over `subject` as an SMT-LIB 2
/// script in the canonical printing (FR-315).
///
/// # Errors
///
/// [`SmtEncodingRefusal`], with the code of FR-315's table, naming the
/// construct and its locus; no script is written.
pub fn encode_smt_query(
    subject: &ModelSubject<'_>,
    item: SmtItem<'_>,
    kind: SmtQueryKind,
    limits: &SmtEncodingLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<u8>, SmtEncodingRefusal> {
    Ok(encode_query(subject, item, kind, limits, false, ctx)?.bytes)
}

/// Encode a bounded exact candidate and its native model binding for the
/// caller to authorize and settle.
/// # Errors
/// The checked item or model is outside the exact fragment, or its encoding
/// stopped under the original caller limits.
#[implements("FR-315-AC-67", "FR-315-AC-69", "FR-315-AC-70")]
pub fn encode_exact_model_candidate<'a>(
    subject: &ModelSubject<'a>,
    clause: &CheckedTemporalClause,
    depth: u64,
    limits: &SmtEncodingLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<ExactModelQuery<'a>, SmtEncodingRefusal> {
    let encoded = encode_query(
        subject,
        SmtItem::Clause(clause),
        SmtQueryKind::Unrolling { depth },
        limits,
        true,
        ctx,
    )?;
    encoded
        .exact
        .ok_or_else(|| SmtEncodingRefusal::fault("an exact model query has a native binding"))
}

struct EncodedQuery<'a> {
    bytes: Vec<u8>,
    exact: Option<ExactModelQuery<'a>>,
}

fn encode_query<'a>(
    subject: &ModelSubject<'a>,
    item: SmtItem<'_>,
    kind: SmtQueryKind,
    limits: &SmtEncodingLimits,
    exact: bool,
    ctx: &mut EvalContext<'_>,
) -> Result<EncodedQuery<'a>, SmtEncodingRefusal> {
    let clause = match item {
        SmtItem::Clause(clause) => Some(clause),
        SmtItem::DeadlockFreedom => None,
    };
    if exact
        && !clause.is_some_and(|clause| {
            clause.property_form() == Some(PropertyForm::BoundedMltl)
                && clause.activation() == Activation::Origin
                && clause.profile() == TemporalProfile::EventPositionFalseExtension
                && clause.clock() == "model-steps"
                && clause.captures().is_empty()
                && clause.fairness().is_empty()
        })
    {
        return Err(Refusal::ItemForm {
            form: "an exact model item outside TP-2 `on origin` false-extension",
        }
        .into());
    }
    let mut bounded = None;
    let mut monitor = None;
    if let Some(clause) = clause {
        let evaluator_clause = clause;
        // Row 1: item-form.
        let form = clause.property_form().ok_or(Refusal::ItemForm {
            form: "a clause with no recorded property form",
        })?;
        if form == PropertyForm::Liveness {
            return Err(Refusal::ItemForm {
                form: "a TP-4 liveness clause, whose refutations are lassos",
            }
            .into());
        }
        if form == PropertyForm::BoundedMltl {
            let shape = match clause.activation() {
                Activation::Origin => bounded_shape(evaluator_clause),
                Activation::Each { .. } => closure_shape(evaluator_clause)
                    .filter(|(kind, _, _)| matches!(kind, BoundedKind::Eventually)),
            };
            bounded = Some(
                shape
                    .map(|(kind, upper, atom)| {
                        (
                            kind,
                            upper,
                            FormulaNodeId::from_arena_index(atom.index()),
                        )
                    })
                    .ok_or(Refusal::ItemForm {
                        form: "a TP-2 clause other than a bounded `always` or `eventually` of one state predicate",
                    })?,
            );
        }
        // A TP-1, TP-3 or deadlock-freedom item binds infinite-trace; only a
        // TP-2 item binds false-extension (FR-315 "Internal faults").
        if bounded.is_none() && clause.profile() == TemporalProfile::EventPositionFalseExtension {
            return Err(SmtEncodingRefusal::fault(
                "a TP-1 or TP-3 item binds infinite-trace",
            ));
        }
        if bounded.is_none() || clause.activation() != Activation::Origin {
            let invariant = invariant_atom(evaluator_clause);
            if form == PropertyForm::ReachableInvariant
                && clause.activation() == Activation::Origin
                && invariant.is_none()
            {
                return Err(SmtEncodingRefusal::fault("a TP-1 item holds its one atom"));
            }
            if clause.activation() != Activation::Origin || invariant.is_none() {
                let table = MonitorTable::of(
                    evaluator_clause,
                    limits.max_monitor_atoms,
                    limits.max_monitor_states,
                );
                if let Err(refusal @ SmtEncodingRefusal::Refused(Refusal::ItemTranslation(_))) =
                    &table
                {
                    return Err(refusal.clone());
                }
                if table.as_ref().is_ok_and(|table| table.atoms().is_empty()) {
                    return Err(SmtEncodingRefusal::fault("a TP-3 item has an atom"));
                }
                monitor = Some(table);
            }
        }
        // Row 2: profile.
        if !matches!(
            clause.profile(),
            TemporalProfile::InfiniteTrace | TemporalProfile::EventPositionFalseExtension
        ) {
            return Err(Refusal::Profile.into());
        }
        // Row 3: query-kind.
        if bounded.is_some()
            && clause.activation() == Activation::Origin
            && !matches!(kind, SmtQueryKind::Unrolling { .. })
        {
            return Err(Refusal::QueryKind {
                kind: kind.name(),
                form: "a TP-2 `on origin` item",
            }
            .into());
        }
        if bounded.is_some()
            && clause.activation() == (Activation::Each { guarded: true })
            && !matches!(kind, SmtQueryKind::Unrolling { .. })
        {
            return Err(Refusal::QueryKind {
                kind: kind.name(),
                form: "a guarded TP-2 `on each` item",
            }
            .into());
        }
        if clause.activation() == Activation::Origin {
            if let (Some((BoundedKind::Eventually, upper, _)), SmtQueryKind::Unrolling { depth }) =
                (bounded, kind)
            {
                if depth < upper {
                    return Err(Refusal::QueryKind {
                        kind: kind.name(),
                        form: "an `eventually[0,u]` item below its horizon",
                    }
                    .into());
                }
            }
        }
    }
    // Only a TP-2 item is read past the end of a finite behaviour.
    let infinite = bounded.is_none();
    // Row 4: the subject's admission.
    let system = ModelSystem::new(subject.simulation.clone(), ctx).map_err(|failure| {
        SmtEncodingRefusal::admission(failure, |failure| {
            Refusal::SubjectAdmission(Box::new(failure)).into()
        })
    })?;
    // Rows 5 to 8: FR-125's instancing outcomes in its order, from the one
    // `claim_instances`, before the subject rows that follow them.
    let claimed = match clause {
        Some(clause) => {
            if !matches!(&clause.over().1, filament_exact::ValueType::Reference(_)) {
                return Err(SmtEncodingRefusal::fault("an `over` that is no reference"));
            }
            Some(
                system
                    .claim_instances(&clause.over().1, ctx.bounds(), ctx.builder())
                    .map_err(SmtEncodingRefusal::instancing)?,
            )
        }
        None => None,
    };
    // Rows 9 to 13: the subject.
    if exact {
        let initial = system
            .initial_states(ctx)
            .map_err(|failure| match failure {
                ExpansionFailure::Stopped(record) => SmtEncodingRefusal::Stopped(record),
                ExpansionFailure::Allocation { requested_bytes } => {
                    SmtEncodingRefusal::Allocation {
                        requested: requested_bytes,
                    }
                }
                ExpansionFailure::Fault(_)
                | ExpansionFailure::NativePredicateProvider(_) => SmtEncodingRefusal::fault("model-construction"),
            })?;
        if initial
            .iter()
            .any(|state| !state.state().extents.is_empty())
        {
            return Err(Refusal::ItemForm {
                form: "an exact model subject with unencoded relationship extents",
            }
            .into());
        }
    }
    let symbolic = system.symbolic(ctx)?;
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let mut footprint = ExactModelFootprint::default();
    let layout =
        StateLayout::with_exact(&symbolic, exact.then_some(&mut footprint), bounds, storage)?;
    // Row 12: parameter-domain.
    check_domains(&symbolic, (bounds, storage))?;
    // Row 13: field-domain. The copy-0 reading expands what the query
    // expands, so it finds the refusal before the rows after it.
    let expands = !infinite || clause.is_none();
    let mut apps = None;
    let mut first = None;
    if count_applications(&symbolic) <= limits.max_applications {
        let built = applications(&symbolic, limits.max_applications, (bounds, storage))?;
        let read = CopyFacts::read(
            (&symbolic, &layout),
            &built,
            &StateCopy::failure(0),
            expands,
            limits.max_candidates,
            (bounds, storage),
        );
        // A stop ends the encoding here: no later row's refusal replaces it.
        if let Err(
            refusal @ (SmtEncodingRefusal::Refused(Refusal::FieldDomain { .. })
            | SmtEncodingRefusal::Stopped(_)),
        ) = &read
        {
            return Err(refusal.clone());
        }
        first = Some(read);
        apps = Some(built);
    }

    // Row 14: the instances' types.
    let mut instances = Vec::new();
    let mut node = None;
    if let (Some(clause), Some(found)) = (clause, &claimed) {
        if exact && found.as_slice().len() != 1 {
            return Err(Refusal::SeveralInstances {
                count: found.as_slice().len(),
            }
            .into());
        }
        let over = match &clause.over().1 {
            filament_exact::ValueType::Reference(over) => over.clone(),
            _ => return Err(SmtEncodingRefusal::fault("an `over` that is no reference")),
        };
        for instance in found.as_slice() {
            let position = symbolic.objects.iter().position(|object| {
                object.population == instance.population && object.key == instance.key
            });
            let position = match position {
                Some(position)
                    if symbolic.types.conforms(
                        &symbolic.objects[position].type_id,
                        &over,
                        bounds,
                        storage,
                    )? =>
                {
                    position
                }
                _ => {
                    return Err(Refusal::InstanceType {
                        key: instance.key.clone(),
                    }
                    .into())
                }
            };
            instances.push(position);
        }
        node = Some(
            symbolic
                .package
                .checked()
                .temporal_clauses()
                .iter()
                .find(|node| node.clause() == clause)
                .ok_or(Refusal::ItemForm {
                    form: "a clause the package does not emit",
                })?,
        );
    }
    // Row 15: the size measures, in order.
    let depth = kind.depth();
    let per_position = layout
        .objects()
        .iter()
        .flat_map(|object| object.fields())
        .map(|field| field.constants())
        .sum::<u64>()
        + u64::try_from(if monitor.is_some() {
            instances.len().max(1)
        } else {
            0
        })
        .unwrap_or(u64::MAX)
        + u64::from(!infinite);
    let constants = depth
        .saturating_add(1)
        .saturating_mul(per_position)
        .saturating_add(depth.saturating_mul(symbolic_parameter_count(&symbolic)));
    if constants > limits.max_constants {
        return Err(too_large(
            Measure::Constants,
            constants,
            limits.max_constants,
        ));
    }
    let applications_count = count_applications(&symbolic);
    if applications_count > limits.max_applications {
        return Err(too_large(
            Measure::Applications,
            applications_count,
            limits.max_applications,
        ));
    }
    let property = match (clause, monitor) {
        (None, _) => Property::Deadlock,
        (Some(clause), Some(table)) => Property::Monitor {
            table: table?,
            indexed: clause.activation() != Activation::Origin || instances.len() > 1,
        },
        (Some(clause), None) => {
            let evaluator_clause = clause;
            match (bounded, invariant_atom(evaluator_clause)) {
                (Some((shape, upper, atom)), _) => Property::Bounded(shape, upper, atom),
                (None, Some(atom)) => {
                    Property::Invariant(FormulaNodeId::from_arena_index(atom.index()))
                }
                (None, None) => return Err(SmtEncodingRefusal::fault("an item with no property")),
            }
        }
    };
    let (Some(apps), Some(first)) = (apps, first) else {
        return Err(SmtEncodingRefusal::fault(
            "applications read before their count",
        ));
    };
    // Row 15 `candidates`, then row 16 `out-of-fragment` of the reading.
    let first = first?;
    let terminals = fsl_package_read::source_read::resolve_terminals(symbolic.package)
        .map_err(|_| SmtEncodingRefusal::fault("the package's terminal nodes did not resolve"))?;
    let query = Query {
        kind,
        layout: &layout,
        subject: &symbolic,
        apps,
        atoms: node.map(|node| Atoms {
            node,
            clause: clause.map_or("", |clause| clause.name()),
            layout: &layout,
            subject: &symbolic,
            instances,
            bounds,
            storage,
        }),
        property,
        infinite,
        exact,
        exact_atoms: None,
        first,
        limits,
        terminals,
        bounds,
        storage,
    };
    let direct = match &query.property {
        Property::Bounded(shape, upper, atom) => Some((*shape, *upper, *atom)),
        _ => None,
    };
    let bytes = query.script(exact.then_some(&mut footprint))?.render()?;
    if !exact {
        return Ok(EncodedQuery { bytes, exact: None });
    }
    let instance = claimed
        .as_ref()
        .and_then(|found| found.as_slice().first())
        .ok_or_else(|| SmtEncodingRefusal::fault("an exact bounded query has one native instance"))?
        .clone();
    let (shape, cover, atom) = direct
        .ok_or_else(|| SmtEncodingRefusal::fault("an exact bounded query has its direct shape"))?;
    let node = node.ok_or_else(|| {
        SmtEncodingRefusal::fault("an exact bounded query has its checked clause")
    })?;
    Ok(EncodedQuery {
        bytes: Vec::new(),
        exact: Some(ExactModelQuery {
            bytes,
            depth,
            cover,
            shape,
            atom,
            node,
            instance,
            footprint,
            layout,
            symbolic,
            system,
        }),
    })
}

/// One query under construction.
struct Query<'q, 'a> {
    kind: SmtQueryKind,
    layout: &'q StateLayout,
    subject: &'q SymbolicSubject<'a>,
    apps: Vec<Application<'q, 'a>>,
    atoms: Option<Atoms<'q, 'a>>,
    property: Property,
    /// Whether the profile is infinite-trace. Under event-position
    /// false-extension a behaviour may end before `depth`.
    infinite: bool,
    exact: bool,
    exact_atoms: Option<ExactAtoms>,
    /// The facts of copy 0, read before the instances were checked.
    first: CopyFacts,
    limits: &'q SmtEncodingLimits,
    /// FR-411: the package's `terminal` declarations, read from its emitted
    /// `temporal`/`terminal` nodes.
    terminals: Vec<fsl_package_read::source_read::PackageTerminal<'a>>,
    bounds: &'q Bounds,
    storage: &'q StorageBudget,
}

struct ExactAtoms {
    copies: Vec<(Term, Term)>,
    _storage: StorageLease,
}

impl<'q> Query<'q, '_> {
    /// The limits and storage the query's terms are built under.
    fn route(&self) -> (&'q Bounds, &'q StorageBudget) {
        (self.bounds, self.storage)
    }

    fn monitor(&self) -> Option<&MonitorTable> {
        match &self.property {
            Property::Monitor { table, .. } => Some(table),
            _ => None,
        }
    }

    fn monitor_value_for(&self, position: u64, instance: usize) -> Result<Term, Stop> {
        Term::constant(
            self.monitor_symbol_for(position, instance),
            self.bounds,
            self.storage,
        )
    }

    fn monitor_count(&self) -> usize {
        match &self.property {
            Property::Monitor { indexed: true, .. } => self.instances().max(1),
            Property::Monitor { indexed: false, .. } => 1,
            _ => 0,
        }
    }

    fn monitor_symbol(&self, position: u64) -> String {
        match &self.property {
            Property::Monitor { indexed: true, .. } => format!("m{position}.0"),
            _ => format!("m{position}"),
        }
    }

    fn monitor_symbol_for(&self, position: u64, instance: usize) -> String {
        match &self.property {
            Property::Monitor { indexed: true, .. } => format!("m{position}.{instance}"),
            _ => self.monitor_symbol(position),
        }
    }

    /// The last position the claim reads.
    fn horizon(&self) -> u64 {
        let depth = self.kind.depth();
        match &self.property {
            Property::Bounded(_, upper, _) => depth.min(*upper),
            _ => depth,
        }
    }

    /// The flag that marks `position` as past the end of a finite behaviour.
    fn ended(&self, position: u64) -> Result<Option<Term>, Stop> {
        if self.infinite {
            Ok(None)
        } else {
            ended_constant(position, self.bounds, self.storage).map(Some)
        }
    }

    /// A failure `failure` at `position`, which needs the copy to be live:
    /// `(and (not h<p>) F)` under false-extension.
    fn live(&self, position: u64, failure: Term) -> Result<Term, Stop> {
        match self.ended(position)? {
            Some(ended) => Term::all(
                [Term::not(ended, self.bounds, self.storage)?, failure],
                self.bounds,
                self.storage,
            ),
            None => Ok(failure),
        }
    }

    /// The facts of copy `position`.
    fn facts(&self, position: u64) -> Result<CopyFacts, SmtEncodingRefusal> {
        if position == 0 {
            return Ok(self.first.checked_copy(self.bounds, self.storage)?);
        }
        CopyFacts::read(
            (self.subject, self.layout),
            &self.apps,
            &StateCopy::failure(position),
            !self.infinite || matches!(self.property, Property::Deadlock),
            self.limits.max_candidates,
            self.route(),
        )
    }

    /// The value and definedness of `atom` of `instance` at `position`.
    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: usize,
        position: u64,
    ) -> Result<(Term, Term), SmtEncodingRefusal> {
        if let Some(exact) = &self.exact_atoms {
            let (value, defined) = exact
                .copies
                .get(usize::try_from(position).unwrap_or(usize::MAX))
                .ok_or_else(|| {
                    SmtEncodingRefusal::fault("an exact atom has its prepared position")
                })?;
            return Ok((
                value.checked_copy(self.bounds, self.storage)?,
                defined.checked_copy(self.bounds, self.storage)?,
            ));
        }
        let atoms = self
            .atoms
            .as_ref()
            .ok_or_else(|| SmtEncodingRefusal::fault("an item with no atoms"))?;
        atoms.read(atom, instance, &StateCopy::at(position), None)
    }

    fn guard(&self, instance: usize, position: u64) -> Result<(Term, Term), SmtEncodingRefusal> {
        self.atoms
            .as_ref()
            .ok_or_else(|| SmtEncodingRefusal::fault("an item with no activation"))?
            .guard(instance, &StateCopy::at(position))
    }

    /// An atom of the monitor's letter.
    fn letter_atom(
        &self,
        atom: FormulaNodeId,
        instance: usize,
        position: u64,
    ) -> Result<Term, SmtEncodingRefusal> {
        Ok(self.atom(atom, instance, position)?.0)
    }

    fn instances(&self) -> usize {
        self.atoms.as_ref().map_or(0, |atoms| atoms.instances.len())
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

    fn script(
        mut self,
        footprint: Option<&mut ExactModelFootprint>,
    ) -> Result<Script, SmtEncodingRefusal> {
        let depth = self.kind.depth();
        let (bounds, storage) = self.route();
        let mut script = if self.exact {
            if has_symbolic_parameters(self.subject) {
                Script::exact_model_quantified(self.limits.max_script_bytes, storage)?
            } else {
                Script::exact_model(self.limits.max_script_bytes, storage)?
            }
        } else if has_symbolic_parameters(self.subject) {
            Script::with_lia(self.limits.max_script_bytes, storage)?
        } else {
            Script::with_max_bytes(self.limits.max_script_bytes, storage)?
        };
        for position in 0..=depth {
            let copy = StateCopy::at(position);
            self.layout.declare(&copy, &mut script, bounds, storage)?;
            if self.monitor().is_some() {
                for instance in 0..self.monitor_count() {
                    script.declare(&self.monitor_symbol_for(position, instance), Sort::Int)?;
                }
            }
            if !self.infinite {
                script.declare(&format!("h{position}"), Sort::Bool)?;
            }
            if position < depth {
                declare_parameters(self.subject, &copy, &mut script, (bounds, storage))?;
            }
            self.check_size(&script)?;
        }
        let exact_fields = footprint
            .as_deref()
            .is_some_and(ExactModelFootprint::has_exact_fields);
        if let Some(footprint) = footprint {
            let (prepared, output) = self.exact_atoms(script, footprint)?;
            self.exact_atoms = Some(prepared);
            script = output;
        }
        for position in 0..=depth {
            for range in self
                .layout
                .ranges(&StateCopy::at(position), bounds, storage)?
            {
                script.assert(&range, bounds, storage)?;
            }
            if position < depth {
                for range in
                    parameter_ranges(self.subject, &StateCopy::at(position), (bounds, storage))?
                {
                    script.assert(&range, bounds, storage)?;
                }
            }
            if let Some(table) = self.monitor() {
                for instance in 0..self.monitor_count() {
                    let range = self.monitor_value_for(position, instance)?.within(
                        &Integer::zero(),
                        &Integer::from(table.states().saturating_sub(1)),
                        bounds,
                        storage,
                    )?;
                    script.assert(&range, bounds, storage)?;
                }
            }
            self.check_size(&script)?;
        }
        if self.kind.starts_initial() {
            let initial = self
                .layout
                .initial(&StateCopy::at(0), self.subject, bounds, storage)?;
            script.assert(&initial, bounds, storage)?;
            if let Some(ended) = self.ended(0)? {
                script.assert(&Term::not(ended, bounds, storage)?, bounds, storage)?;
            }
        }
        if depth > 0 && matches!(self.kind, SmtQueryKind::InductionStep { .. }) {
            // Read the first step and position once, so that a construct
            // outside the fragment is refused before the size is, then see
            // whether the pairwise distinctness alone passes the limit.
            StepRelation::build(
                self.subject,
                self.layout,
                &self.apps,
                (&StateCopy::at(0), &StateCopy::at(1)),
                self.infinite,
                self.route(),
            )?;
            let facts = self.facts(0)?;
            self.disjuncts_at(0, &facts)?;
            self.check_pairs(depth)?;
        }
        for step in 0..depth {
            let relation = StepRelation::build(
                self.subject,
                self.layout,
                &self.apps,
                (&StateCopy::at(step), &StateCopy::at(step + 1)),
                self.infinite,
                self.route(),
            )?;
            let mut assertion = self.step(step, &relation)?;
            if exact_fields {
                let frames = self.layout.exact_frames(
                    &StateCopy::at(step + 1),
                    &StateCopy::at(step),
                    bounds,
                    storage,
                )?;
                assertion = Term::all(std::iter::once(assertion).chain(frames), bounds, storage)?;
            }
            script.assert(&assertion, bounds, storage)?;
            self.check_size(&script)?;
        }
        if let Some(table) = self.monitor() {
            self.assert_monitor(table, &mut script)?;
        }
        if matches!(self.kind, SmtQueryKind::InductionStep { .. }) {
            self.assert_distinct(&mut script)?;
            for position in 0..depth {
                let facts = self.facts(position)?;
                let mut parts = Disjuncts::new(self.limits.max_script_bytes, self.route())?;
                for disjunct in self.disjuncts_at(position, &facts)? {
                    if !disjunct.is_truth(false) {
                        parts.push(&Term::not(disjunct, bounds, storage)?)?;
                    }
                }
                script.assert_joined("and", &parts.parts, "true")?;
                self.check_size(&script)?;
            }
        }
        self.assert_negated(&mut script)?;
        self.check_size(&script)?;
        if script.closing_command_exceeded() {
            return Err(script_bytes(
                self.limits.max_script_bytes.saturating_add(1),
                self.limits.max_script_bytes,
            ));
        }
        Ok(script)
    }

    fn exact_atoms(
        &self,
        script: Script,
        footprint: &mut ExactModelFootprint,
    ) -> Result<(ExactAtoms, Script), SmtEncodingRefusal> {
        let Property::Bounded(_, _, atom) = &self.property else {
            return Err(SmtEncodingRefusal::fault(
                "an exact atom belongs to a bounded item",
            ));
        };
        let atoms = self
            .atoms
            .as_ref()
            .ok_or_else(|| SmtEncodingRefusal::fault("an exact item has an atom"))?;
        let count = usize::try_from(self.horizon().saturating_add(1)).unwrap_or(usize::MAX);
        let bytes = count
            .checked_mul(std::mem::size_of::<(Term, Term)>())
            .ok_or(Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }))?;
        let held = self.storage.reserve(length_amount(bytes))?;
        let mut copies = Vec::new();
        copies.try_reserve_exact(count).map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: bytes,
            })
        })?;
        let mut bindings = ExactBindings::new(script, *self.limits);
        // Each copy reads the same checked atom. Capture its node positions
        // while the first copy is read.
        let mut footprint = Some(footprint);
        for position in 0..=self.horizon() {
            self.bounds.poll()?;
            copies.push(atoms.read(
                *atom,
                0,
                &StateCopy::failure(position),
                Some((&mut bindings, footprint.take())),
            )?);
        }
        Ok((
            ExactAtoms {
                copies,
                _storage: held,
            },
            bindings.into_script(),
        ))
    }

    /// The step assertion from `step` to `step + 1`.
    fn step(&self, step: u64, relation: &StepRelation) -> Result<Term, SmtEncodingRefusal> {
        let (bounds, storage) = self.route();
        if self.infinite {
            return Ok(relation.transition(bounds, storage)?);
        }
        let (was, is) = (
            ended_constant(step, bounds, storage)?,
            ended_constant(step + 1, bounds, storage)?,
        );
        let terminal = self
            .facts(step)?
            .terminal(bounds, storage)?
            .ok_or_else(|| SmtEncodingRefusal::fault("a terminal read that was not asked for"))?;
        Ok(Term::all(
            [
                is.checked_copy(bounds, storage)?.equal(
                    Term::any([was, terminal], bounds, storage)?,
                    bounds,
                    storage,
                )?,
                Term::any(
                    [is, relation.operation_step(bounds, storage)?],
                    bounds,
                    storage,
                )?,
            ],
            bounds,
            storage,
        )?)
    }

    /// The monitor's implications, position by position.
    fn assert_monitor(
        &self,
        table: &MonitorTable,
        script: &mut Script,
    ) -> Result<(), SmtEncodingRefusal> {
        let depth = self.kind.depth();
        for position in 0..=depth {
            for instance in 0..self.monitor_count() {
                let mut letter = Vec::new();
                if table.has_when() {
                    letter.push(self.guard(instance, position)?.0);
                }
                for atom in table.atoms() {
                    letter.push(self.letter_atom(
                        FormulaNodeId::from_arena_index(atom.index()),
                        instance,
                        position,
                    )?);
                }
                for step in table.moves() {
                    let reads = if table.end_letter() == Some(step.letter) {
                        self.ended(position)?.ok_or_else(|| {
                            SmtEncodingRefusal::fault("an end letter without a finite trace")
                        })?
                    } else {
                        letter_term(step.letter, &letter, self.route())?
                    };
                    let reached = self.monitor_value_for(position, instance)?.equal(
                        Term::int(
                            i64::try_from(step.to)
                                .map_err(|_| SmtEncodingRefusal::fault("a monitor state index"))?,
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
                        let before = self.monitor_value_for(position - 1, instance)?.equal(
                            Term::int(
                                i64::try_from(step.from).map_err(|_| {
                                    SmtEncodingRefusal::fault("a monitor state index")
                                })?,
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
            }
            self.check_size(script)?;
        }
        Ok(())
    }

    /// The copies at positions `0..=depth` are pairwise distinct: one
    /// assertion per pair `(j, k)`, `j < k`, `(not (and Q1 ... Qn))` with the
    /// field equalities of copy `k` with copy `j`, then the monitor states'.
    fn assert_distinct(&self, script: &mut Script) -> Result<(), SmtEncodingRefusal> {
        let depth = self.kind.depth();
        self.check_pairs(depth)?;
        for left in 0..=depth {
            for right in left + 1..=depth {
                let mut agreements = self.layout.agreements(
                    &StateCopy::at(right),
                    &StateCopy::at(left),
                    self.bounds,
                    self.storage,
                )?;
                if !self.infinite {
                    agreements.insert(
                        0,
                        ended_constant(right, self.bounds, self.storage)?.equal(
                            ended_constant(left, self.bounds, self.storage)?,
                            self.bounds,
                            self.storage,
                        )?,
                    );
                    let later_ended = ended_constant(right, self.bounds, self.storage)?;
                    for agreement in &mut agreements[1..] {
                        *agreement = Term::any(
                            [
                                later_ended.checked_copy(self.bounds, self.storage)?,
                                agreement.take(),
                            ],
                            self.bounds,
                            self.storage,
                        )?;
                    }
                }
                for instance in 0..self.monitor_count() {
                    agreements.push(self.monitor_value_for(right, instance)?.equal(
                        self.monitor_value_for(left, instance)?,
                        self.bounds,
                        self.storage,
                    )?);
                }
                script.assert(
                    &Term::not(
                        Term::all(agreements, self.bounds, self.storage)?,
                        self.bounds,
                        self.storage,
                    )?,
                    self.bounds,
                    self.storage,
                )?;
                self.check_size(script)?;
            }
        }
        Ok(())
    }

    /// The violations of the property at `position`, as disjuncts: for an
    /// `always` item `h<p>` and then the negation of each instance's atom;
    /// for the monitor the rejecting state; for deadlock-freedom a terminal
    /// copy no declaration intends.
    fn violations(
        &self,
        position: u64,
        facts: &CopyFacts,
    ) -> Result<Vec<Term>, SmtEncodingRefusal> {
        let mut violations = Vec::new();
        match &self.property {
            Property::Invariant(atom) | Property::Bounded(BoundedKind::Always, _, atom) => {
                if matches!(&self.property, Property::Bounded(_, upper, _) if position > *upper) {
                    return Ok(violations);
                }
                violations.extend(self.ended(position)?);
                for instance in 0..self.instances() {
                    violations.push(Term::not(
                        self.atom(*atom, instance, position)?.0,
                        self.bounds,
                        self.storage,
                    )?);
                }
            }
            Property::Bounded(BoundedKind::Eventually, ..) => {}
            Property::Monitor { table, .. } => {
                if let Some(rejecting) = table.rejecting() {
                    for instance in 0..self.monitor_count() {
                        violations.push(self.monitor_value_for(position, instance)?.equal(
                            Term::int(
                                i64::try_from(rejecting).map_err(|_| {
                                    SmtEncodingRefusal::fault("a monitor state index")
                                })?,
                                self.bounds,
                                self.storage,
                            )?,
                            self.bounds,
                            self.storage,
                        )?);
                    }
                }
            }
            Property::Deadlock => {
                let terminal = facts.terminal(self.bounds, self.storage)?.ok_or_else(|| {
                    SmtEncodingRefusal::fault("a terminal read that was not asked for")
                })?;
                let (intended, _) = self.intended(position)?;
                violations.push(Term::all(
                    [terminal, Term::not(intended, self.bounds, self.storage)?],
                    self.bounds,
                    self.storage,
                )?);
            }
        }
        Ok(violations)
    }

    /// `P` of DL-1 at `position`: whether a terminal state is intended, and
    /// the condition under which `P` is undefined there.
    fn intended(&self, position: u64) -> Result<(Term, Term), SmtEncodingRefusal> {
        let layout = self.layout;
        let views = Views::of(StateRef::Copy(StateCopy::at(position)));
        let mut value = Vec::new();
        let mut failure = Vec::new();
        for terminal in &self.terminals {
            let (holds, defined) = match terminal.declaration {
                PackageTerminalDeclaration::Any => (Term::truth(true), Term::truth(true)),
                PackageTerminalDeclaration::When(predicate) => {
                    let bindings = match predicate.parameters() {
                        [] => vec![Vec::new()],
                        [(_, filament_exact::ValueType::Reference(context))] => {
                            conforming_objects(self.subject, context, self.bounds, self.storage)?
                                .into_iter()
                                .map(|index| vec![Some(Sym::Object(index))])
                                .collect()
                        }
                        _ => {
                            return Err(SmtEncodingRefusal::fault(
                                "a terminal predicate with invalid parameters",
                            ))
                        }
                    };
                    let mut readings = Vec::new();
                    for binding in bindings {
                        let (value, definition) = Reader::new(
                            layout,
                            self.subject,
                            terminal.name,
                            Observation::Current,
                            Vec::new(),
                            &views,
                            binding,
                            self.route(),
                        )
                        .boolean(predicate.body())?;
                        readings.push((value, definition));
                    }
                    terminal_conjunction(readings, self.route())?
                }
            };
            // An undefined `P` fails only where no earlier declaration
            // already intended the state.
            let (bounds, storage) = self.route();
            failure.push(Term::all(
                [
                    Term::not(
                        Term::any(Term::copies(&value, bounds, storage)?, bounds, storage)?,
                        bounds,
                        storage,
                    )?,
                    Term::not(defined.checked_copy(bounds, storage)?, bounds, storage)?,
                ],
                bounds,
                storage,
            )?);
            value.push(Term::all([defined, holds], bounds, storage)?);
        }
        Ok((
            Term::any(value, self.bounds, self.storage)?,
            Term::any(failure, self.bounds, self.storage)?,
        ))
    }

    /// The disjuncts of the negated property at `position`, in FR-315's
    /// order: the violations, the atoms' definedness failures, the
    /// preconditions' failures, the postconditions' failures, and `P`'s.
    fn disjuncts_at(
        &self,
        position: u64,
        facts: &CopyFacts,
    ) -> Result<Vec<Term>, SmtEncodingRefusal> {
        let mut disjuncts = Vec::new();
        if position <= self.horizon() {
            disjuncts.extend(self.violations(position, facts)?);
            match &self.property {
                Property::Invariant(atom) | Property::Bounded(_, _, atom) => {
                    for instance in 0..self.instances() {
                        let failure = Term::not(
                            self.atom(*atom, instance, position)?.1,
                            self.bounds,
                            self.storage,
                        )?;
                        disjuncts.push(self.live(position, failure)?);
                    }
                }
                Property::Monitor { table, .. } => {
                    for instance in 0..self.monitor_count() {
                        if table.has_when() {
                            let defined = self.guard(instance, position)?.1;
                            disjuncts.push(
                                self.live(
                                    position,
                                    Term::not(defined, self.bounds, self.storage)?,
                                )?,
                            );
                        }
                        for atom in table.atoms() {
                            let failure = Term::not(
                                self.atom(
                                    FormulaNodeId::from_arena_index(atom.index()),
                                    instance,
                                    position,
                                )?
                                .1,
                                self.bounds,
                                self.storage,
                            )?;
                            disjuncts.push(self.live(position, failure)?);
                        }
                    }
                }
                Property::Deadlock => {}
            }
        }
        for failure in facts
            .precondition_failures()
            .iter()
            .chain(facts.postcondition_failures())
        {
            let failure = failure.checked_copy(self.bounds, self.storage)?;
            disjuncts.push(self.live(position, failure)?);
        }
        if matches!(self.property, Property::Deadlock) {
            let terminal = facts.terminal(self.bounds, self.storage)?.ok_or_else(|| {
                SmtEncodingRefusal::fault("a terminal read that was not asked for")
            })?;
            disjuncts.push(Term::all(
                [terminal, self.intended(position)?.1],
                self.bounds,
                self.storage,
            )?);
        }
        Ok(disjuncts)
    }

    /// The negated property: one disjunction, a disjunct equal to an earlier
    /// one printed once.
    fn assert_negated(&self, script: &mut Script) -> Result<(), SmtEncodingRefusal> {
        let depth = self.kind.depth();
        let positions = if matches!(self.kind, SmtQueryKind::InductionStep { .. }) {
            depth..=depth
        } else {
            0..=depth
        };
        let mut parts =
            Disjuncts::new(self.limits.max_script_bytes, self.route())?.exact(self.exact);
        if let Property::Bounded(BoundedKind::Eventually, _, atom) = &self.property {
            // Per instance, the atom is false or past the end at every
            // position of the horizon.
            for instance in 0..self.instances() {
                let mut every = Vec::new();
                for position in 0..=self.horizon() {
                    let missed = Term::not(
                        self.atom(*atom, instance, position)?.0,
                        self.bounds,
                        self.storage,
                    )?;
                    every.push(Term::any(
                        self.ended(position)?.into_iter().chain([missed]),
                        self.bounds,
                        self.storage,
                    )?);
                }
                parts.push(&Term::all(every, self.bounds, self.storage)?)?;
            }
        }
        for position in positions {
            let facts = self.facts(position)?;
            for disjunct in self.disjuncts_at(position, &facts)? {
                parts.push(&disjunct)?;
            }
        }
        script.assert_joined("or", &parts.parts, "false")?;
        Ok(())
    }
}
