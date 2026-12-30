// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-330-AC-17: run a temporal clause over caller-supplied record samples.

use fsl_replay_base::result::TemporalDecisiveExt as _;
use fsl_replay_spine::spine::clause_request::ClauseRunSourceExt as _;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::FormulaNodeId as SourceFormulaNodeId;
use filament_checked::model::temporal::TemporalProfile;
use filament_checked::model::temporal::UnaryTemporal;
use filament_exact::{Cancel, Origin, Role, Value, ValueLimits, ValueType};
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::temporal::{FirstUndefined, TemporalOutcome, DEFAULT_MAX_WINDOW_VALUES};
use fsl_foundation::source_map::NativeLanguage;
use fsl_semantics::model::observation::{DocumentProvision, ObservationLimits, Provisions};
use ix_trace_rs::implements;

#[cfg(test)]
use super::TemporalUndefinedCause;
use super::{
    front_end, ClauseDisposition, ClauseRunRefusal, ClauseRunReport, ClauseRunSource,
    ClauseRunUsage, CompiledRun, RunRefusal,
};
pub(crate) use fsl_replay_engine::source_finite_subject::{
    map_outcome, push_subject_sample, read_subject_letter, reread_subject_stop, SubjectInput,
    SubjectSamples,
};

/// Inputs for the non-model trace-subject clause route.
pub struct TraceSubjectClauseRequest {
    /// Program source bytes or an extracted native source.
    pub source: ClauseRunSource,
    /// The package manifest's top-level name.
    pub package_name: String,
    /// FR-056 package input.
    pub packages: fsl_semantics::model::intake::ModelPackageInput,
    /// FR-099 dependency input.
    pub dependencies: super::DependencyInput,
    /// The selected temporal clause.
    pub name: String,
    /// The caller's declared record type for the samples.
    pub subject: ValueType,
    /// Ordered samples, one record for each event position.
    pub samples: Vec<Value>,
    /// Spine stage limits.
    pub limits: super::SpineLimits,
    /// The route's value limits.
    pub accounting: ValueLimits,
    /// The caller's cancellation handle for the whole route.
    pub cancel: Cancel,
}

/// Run one temporal clause on a closed finite event-position trace of record
/// samples. Model-subject clauses continue to use [`super::run_clause`].
#[implements("NFR-141-AC-10", "FR-330-AC-17")]
pub fn run_trace_subject_clause(
    request: TraceSubjectClauseRequest,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    let unit = request.source.unit();
    let parser_context = fsl_cst::ParserContext::new();
    if unit.bytes.is_empty() {
        return Err(ClauseRunRefusal::EmptySource);
    }
    let empty_report = |disposition| ClauseRunReport {
        binding: None,
        basis: super::undecided_basis(&disposition),
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        member_reads: Vec::new(),
        disposition,
        usage: ClauseRunUsage::default(),
        consequent_source_events: super::ConsequentSourceEvents::Unavailable,
        finite_window: None,
        counterexample: None,
        decisive: None,
        ledger: None,
        authenticated_temporal_selection: None,
        refused_at: None,
    };
    if let Some(language) = unit.language {
        if NativeLanguage::of(language).is_none() {
            return Ok(empty_report(ClauseDisposition::UnknownLanguage {
                language: language.to_owned(),
            }));
        }
    }
    let bounds = fsl_replay_spine::route::route_bounds(request.accounting, &request.cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let cancel = bounds.cancel();
    let compile = || -> Result<_, front_end::FrontEndFailure> {
        let parsed = front_end::parse_with_context(
            &front_end::ParseRequest {
                source: unit.identity,
                path: unit.path,
                bytes: unit.bytes,
            },
            request.limits.source,
            cancel,
            &parser_context,
        )?
        .into_value();
        if let Some(actual) = super::extracted_clause_count(&unit, &parsed).filter(|n| *n > 1) {
            return Ok(Err(actual));
        }
        let temporal_selections = temporal_clock_selections(&parsed);
        let models = front_end::select(
            &parsed,
            &request.packages,
            request.limits.model,
            &bounds,
            ctx.builder(),
        )?
        .into_value();
        let checked = fsl_replay_engine::spine::check(
            fsl_replay_spine::spine::CheckSubject {
                parsed: &parsed,
                execution_points: Some(&fsl_replay_spine::spine::StateClauseExecutionPoints::new()),
            },
            fsl_replay_spine::spine::UnitCheckOptions {
                temporal_selections: &temporal_selections,
                ..fsl_replay_spine::spine::UnitCheckOptions::new(
                    request.package_name.clone(),
                    &models,
                    &request.dependencies,
                    request.limits,
                    &bounds,
                    ctx.builder(),
                )
            },
        )?
        .into_value();
        let emitted = fsl_replay_engine::spine::package_with_temporal_selections(
            &checked,
            &temporal_selections,
            request.limits.package,
            cancel,
        )?
        .into_value();
        Ok(Ok((models, checked, emitted)))
    };
    let (_models, checked, emitted) = match compile() {
        Ok(Ok(compiled)) => compiled,
        Ok(Err(actual)) => {
            return Ok(empty_report(ClauseDisposition::ExtractionClauseCount {
                actual,
            }));
        }
        Err(failure) => {
            let disposition = match front_end::refusal_or_fault(failure) {
                Ok(refusal) => ClauseDisposition::Compile(refusal),
                Err(front_end::FrontEndStop::Cancelled(cause)) => {
                    ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::Cancelled(cause)))
                }
                Err(front_end::FrontEndStop::Kernel(stop)) => {
                    ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::KernelStop(stop)))
                }
                Err(front_end::FrontEndStop::Fault(fault)) => {
                    ClauseDisposition::EvaluateFault(fault)
                }
            };
            return Ok(empty_report(disposition));
        }
    };
    let package = checked.package();
    let empty_snapshots = DocumentProvision::default();
    let empty_invocations = DocumentProvision::default();
    let mut sources = Vec::with_capacity(1 + checked.libraries().len());
    sources.push(checked.source().clone());
    sources.extend(checked.libraries().iter().cloned());
    let run = CompiledRun {
        ordinary_temporal: false,
        bounds: &bounds,
        consequent_limits: None,
        packages: &request.packages,
        model_limits: request.limits.model,
        provisions: Provisions {
            snapshots: &empty_snapshots,
            invocations: &empty_invocations,
        },
        observation_limits: ObservationLimits::default(),
        package,
        package_name: &request.package_name,
        sources: &sources,
        progress_capacity: request.limits.progress.covered_positions,
        emit: request.limits.package.emit(),
    };
    let mut report = run_subject_observing(
        &run,
        &request.name,
        &request.subject,
        SubjectInput::Direct(&request.samples),
        DEFAULT_MAX_WINDOW_VALUES,
        &mut None,
        &mut ctx,
    );
    report.binding = Some(Box::new(super::RunBinding {
        package_id: emitted.package().identity().clone(),
        claim: super::temporal_claim(package, &request.name),
    }));
    Ok(report)
}

/// Inputs for the non-model trace-subject clause route over a checked
/// package the caller already holds (FR-283 `Samples`).
pub struct PackageTraceSubjectRequest<'a> {
    /// The checked package the clause is declared in.
    pub package: &'a fsl_package::CheckedPackage,
    /// The unit's and each library's source the package was checked from.
    pub sources: &'a [fsl_foundation::source::Source],
    /// FR-056's package input.
    pub packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    /// The limits the domain packages are re-normalized under.
    pub model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    /// The selected temporal clause.
    pub name: &'a str,
    /// The caller's declared record type for the samples.
    pub subject: &'a ValueType,
    /// Ordered samples, one record for each event position.
    pub samples: &'a [Value],
    /// The route's value limits.
    pub accounting: ValueLimits,
    /// FR-194's window limit, `monitor.max_window_values`.
    pub max_window_values: u64,
    /// The caller's cancellation handle for the whole route.
    pub cancel: &'a Cancel,
}

/// Run a checked package clause over FR-283 finite samples. Its profile
/// determines whether the samples are a closed trace or a finite prefix.
#[implements("FR-283-AC-11", "FR-895-AC-72", "FR-895-AC-73")]
pub fn run_package_trace_subject(request: &PackageTraceSubjectRequest<'_>) -> ClauseRunReport {
    let empty = DocumentProvision::default();
    let bounds = fsl_replay_spine::route::route_bounds(request.accounting, request.cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let run = CompiledRun {
        ordinary_temporal: false,
        bounds: &bounds,
        consequent_limits: None,
        packages: request.packages,
        model_limits: request.model_limits,
        provisions: Provisions {
            snapshots: &empty,
            invocations: &empty,
        },
        observation_limits: ObservationLimits::default(),
        package: request.package,
        package_name: fsl_package::emitted_package_name(request.package).unwrap_or_default(),
        sources: request.sources,
        progress_capacity: 0,
        emit: fsl_replay_spine::spine::PackageEmissionLimits::default().emit(),
    };
    run_subject_observing(
        &run,
        request.name,
        request.subject,
        SubjectInput::Finite(SubjectSamples::Values(request.samples)),
        request.max_window_values,
        &mut None,
        &mut ctx,
    )
}

/// Evaluate a record subject, retaining the first undefined `holds` reading
/// other than a data shortfall for the counterexample (FR-330 Outputs).
#[implements("FR-330-AC-17", "FR-283-AC-11", "FR-895-AC-72", "FR-895-AC-73")]
pub(super) fn run_subject_observing(
    run: &CompiledRun<'_>,
    name: &str,
    subject: &ValueType,
    input: SubjectInput<'_>,
    max_window_values: u64,
    first_undefined: &mut Option<FirstUndefined>,
    ctx: &mut EvalContext<'_>,
) -> ClauseRunReport {
    use fsl_replay_engine::source_finite_subject::{
        run_ordinary_source_subject, run_source_subject, SourceSubjectRefusal,
    };
    let evaluate = if run.ordinary_temporal {
        run_ordinary_source_subject
    } else {
        run_source_subject
    };
    let native = match evaluate(run.package, name, subject, input, max_window_values, ctx) {
        Ok(native) => native,
        Err(SourceSubjectRefusal::MissingName) => {
            return run.report(ClauseDisposition::MissingName {
                name: name.to_owned(),
            })
        }
        Err(SourceSubjectRefusal::InvalidValue) => {
            return run.report(refuse("invalid-value", BTreeMap::new()));
        }
        Err(SourceSubjectRefusal::Cancelled(cause)) => {
            return run.report(ClauseDisposition::Temporal(
                super::TemporalVerdict::Cancelled(cause),
            ));
        }
        Err(SourceSubjectRefusal::Stopped(stop)) => {
            return run.report(super::temporal::carried_stop(ctx, stop));
        }
    };
    let fsl_replay_engine::source_finite_subject::SourceSubjectRun {
        node,
        result,
        inactive,
        observed_false,
        undefined_atom,
        first_undefined: undefined,
        atom_values,
        refused,
    } = native;
    *first_undefined = undefined;
    // FR-327 "Refused condition": a stop at a refused condition reports the
    // refusal's own record, at stage `evaluate`.
    if let (Some(evaluation), Err(fsl_eval::temporal::TemporalRefusal::ConditionRefused { at })) =
        (refused, &result)
    {
        let mut report = subject_report(
            node,
            Ok(fsl_eval::temporal::TemporalOutcomeView::Owned(
                TemporalOutcome::Pending,
            )),
            false,
            None,
            &BTreeMap::new(),
            ClauseRunUsage::default(),
            ctx,
        );
        report.disposition = super::temporal::refused_disposition(
            evaluation,
            run.package.checker_record(),
            run.sources,
            ctx,
        );
        report.basis = super::undecided_basis(&report.disposition);
        report.refused_at = Some(at.index());
        return report;
    }
    let mut report = subject_report(
        node,
        result.map(fsl_eval::temporal::TemporalOutcomeView::Owned),
        inactive,
        undefined_atom,
        &atom_values,
        ClauseRunUsage::default(),
        ctx,
    );
    if let Some(at) = observed_false {
        observed_root_decisive(node, &mut report, at, ctx);
    }
    report
}

/// Cite the actual atom and observation that refuted the origin activation.
pub(crate) fn observed_root_decisive(
    node: &CheckedTemporalClauseNode,
    report: &mut ClauseRunReport,
    at: u64,
    ctx: &EvalContext<'_>,
) {
    let Some(atom) = fsl_eval::temporal::observed_root_atom(node.clause())
    else {
        return;
    };
    observed_root_decisive_at(node.identity(), atom, report, at, ctx);
}

pub(super) fn observed_root_decisive_at(
    key: &filament_exact::NodeKey,
    atom: filament_checked::model::temporal::FormulaNodeId,
    report: &mut ClauseRunReport,
    at: u64,
    ctx: &EvalContext<'_>,
) {
    use filament_semantic_value::value_path::{ObservationIdentity, RuntimeValuePath, ValuePathSubject};

    let Ok(atom) = u64::try_from(atom.index()) else {
        return;
    };
    let origin = Role::construct("expression".to_owned(), ctx.bounds(), ctx.builder())
        .and_then(|role| Origin::construct(role, atom, ctx.bounds(), ctx.builder()));
    let origin = match origin {
        Ok(origin) => origin,
        Err(stop) => {
            report.disposition = super::temporal::carried_stop(ctx, stop);
            report.basis = super::undecided_basis(&report.disposition);
            return;
        }
    };
    let occurrence = OccurrenceKey::new(key.clone(), origin);
    report.decisive = Some(fsl_replay_base::result::TemporalDecisive::undecided(RuntimeValuePath {
        observation: ObservationIdentity {
            authority: "trace-subject".to_owned(),
            identity: at.to_string(),
        },
        subject: ValuePathSubject::Built(occurrence),
        steps: Vec::new(),
    }).at_position(at));
}

/// FR-330-AC-17's report of the trace-subject clause `node` from the outcome
/// `result` of its evaluation, whether the closed trace left the clause
/// inactive, the last data-shortfall atom it read, the atom
/// values it read (by node and position) for the decisive aggregate, and
/// `usage`. The batch run and FR-820's carried state build it alike.
#[implements("FR-330-AC-17")]
pub(crate) fn subject_report(
    node: &CheckedTemporalClauseNode,
    result: Result<fsl_eval::temporal::TemporalOutcomeView, fsl_eval::temporal::TemporalRefusal>,
    inactive: bool,
    undefined_atom: Option<usize>,
    atom_values: &BTreeMap<(usize, u64), Option<bool>>,
    usage: ClauseRunUsage,
    ctx: &EvalContext<'_>,
) -> ClauseRunReport {
    let (disposition, decisive) = match result {
        Ok(fsl_eval::temporal::TemporalOutcomeView::Owned(outcome)) => {
            let decisive = decisive_aggregate(node, &outcome, atom_values);
            (
                ClauseDisposition::Temporal(if inactive {
                    super::TemporalVerdict::Inactive
                } else {
                    map_outcome(outcome, undefined_atom)
                }),
                decisive,
            )
        }
        Ok(fsl_eval::temporal::TemporalOutcomeView::FamilyIncomplete(cause)) => (
            ClauseDisposition::Temporal(super::TemporalVerdict::SharedFamilyIncomplete(cause)),
            None,
        ),
        Err(_) => (
            ClauseDisposition::EvaluateFault(InternalFault::new(
                "FR-330",
                "trace-subject-temporal-evaluation",
            )),
            None,
        ),
    };
    let mut report = ClauseRunReport {
        binding: None,
        basis: super::undecided_basis(&disposition),
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        member_reads: Vec::new(),
        disposition,
        usage,
        consequent_source_events: super::ConsequentSourceEvents::Unavailable,
        finite_window: None,
        counterexample: None,
        decisive: None,
        ledger: None,
        authenticated_temporal_selection: None,
        refused_at: None,
    };
    if let Some((atom, position)) = decisive {
        let atom = u64::try_from(atom).ok();
        let Some(atom) = atom else {
            return report;
        };
        let origin = Role::construct("expression".to_owned(), ctx.bounds(), ctx.builder())
            .and_then(|role| Origin::construct(role, atom, ctx.bounds(), ctx.builder()));
        let origin = match origin {
            Ok(origin) => origin,
            Err(stop) => {
                report.disposition = super::temporal::carried_stop(ctx, stop);
                report.basis = super::undecided_basis(&report.disposition);
                return report;
            }
        };
        let occurrence = OccurrenceKey::new(node.identity().clone(), origin);
        report.decisive = Some(fsl_replay_base::result::TemporalDecisive::aggregate(
            occurrence,
            position,
            filament_semantic_value::value_path::ObservationIdentity {
                authority: "trace-subject".to_owned(),
                identity: position.to_string(),
            },
        ));
    }
    report
}

/// FR-820: the positions whose atom values the decisive aggregate of a
/// violation at `at` reads: the aggregate root's own position, or the window
/// of a root `always[l, u]`; `None` when the clause reports no decisive
/// aggregate.
pub(crate) fn decisive_reach(node: &CheckedTemporalClauseNode) -> Option<(u64, u64)> {
    let formula = node.clause().formula();
    if !formula
        .nodes()
        .iter()
        .any(|formula_node| matches!(formula_node, FormulaNode::Aggregate))
    {
        return None;
    }
    match formula.nodes().get(formula.root().index())? {
        FormulaNode::Aggregate => Some((0, 0)),
        FormulaNode::Unary {
            operator: UnaryTemporal::Always,
            interval: Some(CheckedInterval::Steps(interval)),
            ..
        } => match interval.upper() {
            filament_semantic_value::bound::TemporalUpper::Finite(upper) => {
                Some((interval.lower(), upper))
            }
            _ => None,
        },
        _ => None,
    }
}

fn decisive_aggregate(
    node: &CheckedTemporalClauseNode,
    outcome: &TemporalOutcome,
    atom_values: &BTreeMap<(usize, u64), Option<bool>>,
) -> Option<(usize, u64)> {
    let TemporalOutcome::Violated { at } = outcome else {
        return None;
    };
    let formula = node.clause().formula();
    let root = formula.nodes().get(formula.root().index())?;
    let (formula_node, start, end) = match root {
        FormulaNode::Aggregate => (formula.root(), at.index(), at.index()),
        FormulaNode::Unary {
            operator: UnaryTemporal::Always,
            interval: Some(CheckedInterval::Steps(interval)),
            operand,
        } => {
            let filament_semantic_value::bound::TemporalUpper::Finite(upper) = interval.upper()
            else {
                return None;
            };
            let start = at.index().checked_add(interval.lower())?;
            let end = at.index().checked_add(upper)?;
            (*operand, start, end)
        }
        _ => return None,
    };
    let positions: BTreeSet<_> = atom_values
        .keys()
        .filter_map(|(_, position)| (*position >= start && *position <= end).then_some(*position))
        .collect();
    first_decisive_aggregate(positions.into_iter().map(|position| {
        descend_false_formula(
            node.clause().formula().nodes(),
            formula_node,
            position,
            atom_values,
        )
    }))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum FormulaDecision {
    True,
    False(Option<(usize, u64)>),
    Unknown,
}

fn first_decisive_aggregate(
    decisions: impl IntoIterator<Item = FormulaDecision>,
) -> Option<(usize, u64)> {
    for decision in decisions {
        match decision {
            FormulaDecision::True | FormulaDecision::Unknown => {}
            FormulaDecision::False(Some(aggregate)) => return Some(aggregate),
            FormulaDecision::False(None) => return None,
        }
    }
    None
}

fn combine_and(left: FormulaDecision, right: FormulaDecision) -> FormulaDecision {
    match left {
        FormulaDecision::False(_) => left,
        FormulaDecision::True => right,
        FormulaDecision::Unknown => match right {
            FormulaDecision::False(_) => right,
            FormulaDecision::True | FormulaDecision::Unknown => FormulaDecision::Unknown,
        },
    }
}

fn combine_or(left: FormulaDecision, right: FormulaDecision) -> FormulaDecision {
    match left {
        FormulaDecision::True => FormulaDecision::True,
        FormulaDecision::False(left_decisive) => match right {
            FormulaDecision::True => FormulaDecision::True,
            FormulaDecision::False(_) => FormulaDecision::False(left_decisive),
            FormulaDecision::Unknown => FormulaDecision::Unknown,
        },
        FormulaDecision::Unknown => match right {
            FormulaDecision::True => FormulaDecision::True,
            FormulaDecision::False(_) | FormulaDecision::Unknown => FormulaDecision::Unknown,
        },
    }
}

fn descend_false_formula(
    nodes: &[FormulaNode],
    formula_node: SourceFormulaNodeId,
    position: u64,
    atom_values: &BTreeMap<(usize, u64), Option<bool>>,
) -> FormulaDecision {
    /// One step of the walk, on an explicit heap stack so a formula of any
    /// depth runs on a small native stack.
    enum Step {
        Decide(SourceFormulaNodeId),
        /// The left operand of an `and` is decided; enter the right one
        /// unless the left is already false.
        AndRight(SourceFormulaNodeId),
        /// The left operand of an `or` is decided; enter the right one
        /// unless the left is already true.
        OrRight(SourceFormulaNodeId),
        CombineAnd,
        CombineOr,
    }
    let mut steps = vec![Step::Decide(formula_node)];
    let mut decisions: Vec<FormulaDecision> = Vec::new();
    while let Some(step) = steps.pop() {
        match step {
            Step::Decide(id) => {
                let Some(formula) = nodes.get(id.index()) else {
                    decisions.push(FormulaDecision::Unknown);
                    continue;
                };
                match formula {
                    FormulaNode::Aggregate | FormulaNode::Holds => {
                        decisions.push(match atom_values.get(&(id.index(), position)) {
                            Some(Some(true)) => FormulaDecision::True,
                            Some(Some(false)) => FormulaDecision::False(
                                matches!(formula, FormulaNode::Aggregate)
                                    .then_some((id.index(), position)),
                            ),
                            Some(None) | None => FormulaDecision::Unknown,
                        });
                    }
                    FormulaNode::And(left, right) => {
                        steps.push(Step::AndRight(*right));
                        steps.push(Step::Decide(*left));
                    }
                    FormulaNode::Or(left, right) => {
                        steps.push(Step::OrRight(*right));
                        steps.push(Step::Decide(*left));
                    }
                    _ => decisions.push(FormulaDecision::Unknown),
                }
            }
            Step::AndRight(right) => {
                if !matches!(decisions.last(), Some(FormulaDecision::False(_))) {
                    steps.push(Step::CombineAnd);
                    steps.push(Step::Decide(right));
                }
            }
            Step::OrRight(right) => {
                if !matches!(decisions.last(), Some(FormulaDecision::True)) {
                    steps.push(Step::CombineOr);
                    steps.push(Step::Decide(right));
                }
            }
            Step::CombineAnd | Step::CombineOr => {
                let right = decisions.pop().unwrap_or(FormulaDecision::Unknown);
                let left = decisions.pop().unwrap_or(FormulaDecision::Unknown);
                decisions.push(if matches!(step, Step::CombineAnd) {
                    combine_and(left, right)
                } else {
                    combine_or(left, right)
                });
            }
        }
    }
    decisions.pop().unwrap_or(FormulaDecision::Unknown)
}

#[cfg(test)]
mod decisive_aggregate_tests {
    use super::*;

    #[ix_trace_rs::trace("TC-840", "FR-330-AC-17")]
    #[test]
    fn a_false_aggregate_decides_after_an_undefined_holds_conjunct() {
        assert_eq!(
            combine_and(
                FormulaDecision::Unknown,
                FormulaDecision::False(Some((1, 0)))
            ),
            FormulaDecision::False(Some((1, 0))),
            "false is decisive for `undefined and false`"
        );
    }

    #[ix_trace_rs::trace("TC-840", "FR-330-AC-17")]
    #[test]
    fn a_false_left_or_operand_precedes_a_false_right_aggregate() {
        assert_eq!(
            combine_or(
                FormulaDecision::False(None),
                FormulaDecision::False(Some((1, 0)))
            ),
            FormulaDecision::False(None),
            "the left false holds operand is selected before the right aggregate"
        );
    }

    #[ix_trace_rs::trace("TC-840", "FR-330-AC-17")]
    #[test]
    fn an_unknown_position_does_not_hide_a_later_false_aggregate() {
        assert_eq!(
            first_decisive_aggregate([
                FormulaDecision::Unknown,
                FormulaDecision::False(Some((1, 1))),
            ]),
            Some((1, 1))
        );
    }
}

#[ix_trace_rs::string_edge]
fn temporal_clock_selections(
    parsed: &front_end::ParsedUnitSource,
) -> Vec<fsl_package_base::TemporalClockSelection> {
    use fsl_forms::DeclarationForm;
    use fsl_package::ClockConfiguration;

    let profiles = &parsed.unit().selections().profiles;
    parsed
        .unit()
        .forms()
        .iter()
        .filter_map(|form| {
            let DeclarationForm::Temporal(clause) = form.form() else {
                return None;
            };
            let selected = profiles
                .iter()
                .find(|profile| profile.selection.alias == clause.profile.alias)?;
            let profile =
                fsl_semantics::check::temporal_profile_from_identity(&selected.selection.identity)?;
            let clock = match profile {
                TemporalProfile::EventPositionFalseExtension => ClockConfiguration::EventPosition {
                    sequence_authority: "caller-supplied-trace".into(),
                },
                TemporalProfile::FixedSampleFalseExtension => ClockConfiguration::FixedSample {
                    epoch: fsl_package::ClockExactNumber::Integer {
                        decimal: "0".into(),
                    },
                    period: fsl_package::ClockExactNumber::Integer {
                        decimal: "1".into(),
                    },
                    unit: "sample".into(),
                },
                TemporalProfile::TimestampedEventFiniteWindow => {
                    ClockConfiguration::TimestampedEvent {
                        timestamp_unit: "caller-supplied-time".into(),
                    }
                }
                TemporalProfile::InfiniteTrace | TemporalProfile::Timed => return None,
            };
            Some(fsl_package::temporal_clock_selection(
                parsed.source().reference().clone(),
                form.span(),
                clock,
            ))
        })
        .collect()
}

fn refuse(cause: &'static str, fields: BTreeMap<&'static str, String>) -> ClauseDisposition {
    ClauseDisposition::Admit(
        fsl_semantics::model::observation::AdmissionFailure::Refused(Box::new(
            fsl_semantics::model::observation::AdmissionRecord {
                catalog: CatalogCode::new("invalid_runtime_input", cause),
                fields: fields.into(),
                path: Vec::new(),
                kernel: None,
            },
        )),
    )
}

#[cfg(test)]
mod tests {
    use super::super::tests::receiver_frames::fixture as model_fixture;
    use super::*;
    use filament_exact::FieldValue;
    use fsl_foundation::SourceIdentity;
    use fsl_semantics::model::intake::ModelPackageInput;

    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
         record Counter { level: Int[0, 9]; }\n\
         record Other { level: Int[0, 9]; }\n\
         temporal A using t over (c: Counter) clock \"events\" on origin {\n\
           always[0,2] (count where holds(c.level != 2) over past[0,0] min_count 1 >= 1)\n\
         }\n\
         temporal B using t over (c: Counter) clock \"events\" on origin {\n\
           always[0,0] (count where holds(c.level > 9) over past[0,0] min_count 0 >= 1)\n\
         }\n\
         temporal Each using t over (c: Counter) clock \"events\" on each (q: Counter) {\n\
           always[0,0] (count where holds(c.level > 9) over past[0,0] min_count 0 >= 1)\n\
         }\n\
         temporal BoundedFalse using t over (c: Counter) clock \"events\" on origin {\n\
           always[0,2] ((count where holds(c.level > 9) over past[0,0] min_count 0 >= 1) and holds(c.level > 0))\n\
         }\n\
         temporal ComposedHeld using t over (c: Counter) clock \"events\" on origin {\n\
           always[0,2] ((count where holds(c.level = 0) over past[0,0] min_count 0 >= 1) and holds(c.level > 0))\n\
         }\n\
         temporal ComposedOr using t over (c: Counter) clock \"events\" on origin {\n\
           always[0,2] ((count where holds(c.level > 9) over past[0,0] min_count 0 >= 1) or holds(c.level > 0))\n\
         }\n\
         temporal ComposedOrReverse using t over (c: Counter) clock \"events\" on origin {\n\
           always[0,2] (holds(c.level > 9) or (count where holds(c.level > 9) over past[0,0] min_count 0 >= 1))\n\
         }\n\
         temporal ComposedNested using t over (c: Counter) clock \"events\" on origin {\n\
           always[0,2] (((count where holds(c.level > 9) over past[0,0] min_count 0 >= 1) and holds(c.level > 0)) and holds(c.level > 0))\n\
         }\n\
         temporal UnknownThenFalse using t over (c: Counter) clock \"events\" on each (q: Counter) {\n\
           always[0,2] (count where holds(c.level = 0) over past[1,1] min_count 1 >= 2)\n\
         }\n\
         temporal Plain using t over (c: Counter) clock \"events\" on origin {\n\
           always[0,0] holds(c.level > 0)\n\
         }\n";

    const UNSUPPORTED_PROFILE_SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile i = \"filament.temporal.fixed-sample.false-extension/v1\";\n\
         record Counter { level: Int[0, 9]; }\n\
         temporal Infinite using i over (c: Counter) clock \"sample\" on origin {\n\
           always[0,0] holds(c.level > 0)\n\
         }\n";

    fn sample(key: filament_exact::NodeKey, level: i64) -> Value {
        let outcome = filament_exact::from_admitted_slots(
            key,
            vec![FieldValue::Present(Value::Integer(level.into()))].into_boxed_slice(),
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        );
        match outcome {
            filament_exact::Outcome::Completed(value) => value,
            filament_exact::Outcome::Stopped(stop) => panic!("fixture sample admits: {stop:?}"),
        }
    }

    fn source(bytes: &str) -> ClauseRunSource {
        ClauseRunSource::Program {
            identity: SourceIdentity::new("agent-ix", "trace-subject-test"),
            path: "trace-subject.native".to_owned(),
            bytes: bytes.as_bytes().to_vec(),
        }
    }

    fn copy_type(value_type: &ValueType) -> ValueType {
        value_type
            .checked_copy(
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("the fixture value type copies within its bounds")
    }

    fn copy_values(values: &[Value]) -> Vec<Value> {
        values
            .iter()
            .map(|value| {
                value
                    .checked_copy(
                        fsl_replay_base::test_support::fixture_bounds(),
                        fsl_replay_base::test_support::fixture_storage(),
                    )
                    .expect("the fixture value copies within its bounds")
            })
            .collect()
    }

    fn checked_types() -> (ValueType, ValueType) {
        let parser_context = fsl_cst::ParserContext::new();
        let identity = SourceIdentity::new("agent-ix", "trace-subject-test");
        let bytes = SOURCE.as_bytes();
        let limits = fsl_replay_spine::spine::SpineLimits::default();
        let cancel = Cancel::new();
        let bounds = fsl_replay_spine::route::test_bounds();
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            1 << 24,
        );
        let parsed = front_end::parse_with_context(
            &front_end::ParseRequest {
                source: &identity,
                path: "trace-subject.native",
                bytes,
            },
            limits.source,
            &cancel,
            &parser_context,
        )
        .expect("source parses")
        .into_value();
        let packages = ModelPackageInput::default();
        let models = front_end::select(&parsed, &packages, limits.model, &bounds, &storage)
            .expect("no models selected")
            .into_value();
        let checked = fsl_replay_engine::spine::check(
            fsl_replay_spine::spine::CheckSubject {
                parsed: &parsed,
                execution_points: Some(&fsl_replay_spine::spine::StateClauseExecutionPoints::new()),
            },
            fsl_replay_spine::spine::UnitCheckOptions {
                temporal_selections: &[],
                ..fsl_replay_spine::spine::UnitCheckOptions::new(
                    "fixture".to_owned(),
                    &models,
                    &fsl_replay_spine::spine::DependencyInput::default(),
                    limits,
                    &bounds,
                    &storage,
                )
            },
        )
        .expect("temporal records check")
        .into_value();
        let types = checked.package().checked().scope().types();
        let composite = |name: &str| {
            ValueType::Composite(
                types
                    .composites()
                    .find(|declaration| declaration.name() == name)
                    .expect("record declaration exists")
                    .key(),
            )
        };
        (composite("Counter"), composite("Other"))
    }

    fn model_subject() -> (String, ModelPackageInput, ValueType) {
        let parser_context = fsl_cst::ParserContext::new();
        let document = serde_json::to_vec(&model_fixture::document(&[], &[]))
            .expect("model fixture serializes");
        let bounds = fsl_replay_spine::route::test_bounds();
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            1 << 24,
        );
        let packages = fsl_model_intake::package_input([document.as_slice()], &bounds, &storage)
            .expect("model fixture is admitted");
        let text = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
             model Counters = {package:?};\n\
             temporal ModelPlain using t over (c: Counters::Counter) clock \"model-steps\" \
             on origin {{ always[0,0] holds(true) }}\n",
            package = model_fixture::PACKAGE,
        );
        let identity = SourceIdentity::new("agent-ix", "trace-subject-model-test");
        let limits = fsl_replay_spine::spine::SpineLimits::default();
        let cancel = Cancel::new();
        let parsed = front_end::parse_with_context(
            &front_end::ParseRequest {
                source: &identity,
                path: "trace-subject-model.native",
                bytes: text.as_bytes(),
            },
            limits.source,
            &cancel,
            &parser_context,
        )
        .expect("model source parses")
        .into_value();
        let models = front_end::select(&parsed, &packages, limits.model, &bounds, &storage)
            .expect("model selected")
            .into_value();
        let checked = fsl_replay_engine::spine::check(
            fsl_replay_spine::spine::CheckSubject {
                parsed: &parsed,
                execution_points: Some(&fsl_replay_spine::spine::StateClauseExecutionPoints::new()),
            },
            fsl_replay_spine::spine::UnitCheckOptions {
                temporal_selections: &[],
                ..fsl_replay_spine::spine::UnitCheckOptions::new(
                    "fixture".to_owned(),
                    &models,
                    &fsl_replay_spine::spine::DependencyInput::default(),
                    limits,
                    &bounds,
                    &storage,
                )
            },
        )
        .expect("the model-subject clause checks")
        .into_value();
        let subject = checked
            .package()
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| node.clause().name() == "ModelPlain")
            .expect("model clause exists")
            .clause()
            .over()
            .1
            .checked_copy(
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("the fixture subject copies within its bounds");
        (text, packages, subject)
    }

    fn request(name: &str, subject: ValueType, samples: Vec<Value>) -> TraceSubjectClauseRequest {
        TraceSubjectClauseRequest {
            source: source(if name == "Infinite" {
                UNSUPPORTED_PROFILE_SOURCE
            } else {
                SOURCE
            }),
            package_name: "fixture".to_owned(),
            packages: ModelPackageInput::default(),
            dependencies: fsl_replay_spine::spine::DependencyInput::default(),
            name: name.to_owned(),
            subject,
            samples,
            limits: fsl_replay_spine::spine::SpineLimits::default(),
            accounting: fsl_replay_base::test_support::scalar_limits(),
            cancel: Cancel::new(),
        }
    }

    #[ix_trace_rs::trace("TC-840", "FR-330-AC-17")]
    #[test]
    fn trace_subject_aggregates_report_insufficient_data_and_decisive_occurrences() {
        let (counter, _) = checked_types();
        let ValueType::Composite(key) = &counter else {
            unreachable!("Counter is a record")
        };
        let samples = Vec::from([0, 1, 2].map(|level| sample(key.clone(), level)));

        let insufficient = run_trace_subject_clause(request("A", copy_type(&counter), copy_values(&samples)))
            .expect("valid input reports");
        assert!(
            matches!(
                insufficient.disposition,
                ClauseDisposition::Temporal(super::super::TemporalVerdict::Undefined {
                    at: 2,
                    cause: TemporalUndefinedCause::InsufficientData {
                        atom: 1,
                        count: 0,
                        min_count: 1,
                    }
                })
            ),
            "{:?}",
            insufficient.disposition
        );
        assert_eq!(insufficient.disposition.category().as_str(), "undefined");
        assert_eq!(insufficient.disposition.exit_code(), 10);
        assert_eq!(insufficient.disposition.truth(), None);
        assert!(insufficient.counterexample.is_none());
        assert!(insufficient.decisive.is_none());

        let violation = run_trace_subject_clause(request("B", copy_type(&counter), samples))
            .expect("valid input reports");
        assert!(matches!(
            violation.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 0 })
        ));
        assert_eq!(violation.disposition.exit_code(), 10);
        assert_eq!(violation.disposition.truth(), Some(false));
        let decisive = violation
            .decisive
            .expect("aggregate false decides the clause");
        assert!(decisive.aggregate.is_some());
        assert_eq!(decisive.position, Some(0));

        let each_samples = Vec::from([0, 1, 2].map(|level| sample(key.clone(), level)));
        let each = run_trace_subject_clause(request("Each", copy_type(&counter), copy_values(&each_samples)))
            .expect("valid on-each input reports");
        assert!(matches!(
            each.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 0 })
        ));
        assert_eq!(
            each.decisive
                .as_ref()
                .and_then(|decisive| decisive.position),
            Some(0),
            "the later false aggregate must not replace the first failing activation"
        );

        let bounded = run_trace_subject_clause(request(
            "BoundedFalse",
            copy_type(&counter),
            copy_values(&each_samples),
        ))
        .expect("valid bounded aggregate input reports");
        assert!(matches!(
            bounded.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 0 })
        ));
        assert_eq!(
            bounded
                .decisive
                .as_ref()
                .and_then(|decisive| decisive.position),
            Some(0),
            "always[0,2] descends to the least eligible false aggregate position"
        );

        let unknown_then_false = run_trace_subject_clause(request(
            "UnknownThenFalse",
            copy_type(&counter),
            copy_values(&each_samples),
        ))
        .expect("valid formula with insufficient then false aggregate reports");
        assert!(matches!(
            &unknown_then_false.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 1 })
        ));
        let decisive = unknown_then_false
            .decisive
            .expect("the later false aggregate decides after earlier insufficient data");
        assert!(decisive.aggregate.is_some());
        assert_eq!(decisive.position, Some(1));

        let composed_aggregate_false = run_trace_subject_clause(request(
            "BoundedFalse",
            copy_type(&counter),
            copy_values(&each_samples),
        ))
        .expect("valid composed formula reports");
        assert!(matches!(
            composed_aggregate_false.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 0 })
        ));
        let decisive = composed_aggregate_false
            .decisive
            .expect("the false aggregate is the first conjunct deciding the activation");
        assert!(decisive.aggregate.is_some());
        assert_eq!(decisive.position, Some(0));

        let composed_holds_false = run_trace_subject_clause(request(
            "ComposedHeld",
            copy_type(&counter),
            copy_values(&each_samples),
        ))
        .expect("valid composed formula reports");
        assert!(matches!(
            composed_holds_false.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 0 })
        ));
        assert!(
            composed_holds_false.decisive.is_none(),
            "a false later aggregate must not replace the first failing holds conjunct"
        );

        let composed_or_false =
            run_trace_subject_clause(request("ComposedOr", copy_type(&counter), copy_values(&each_samples)))
                .expect("valid composed disjunction reports");
        assert!(matches!(
            composed_or_false.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 0 })
        ));
        let decisive = composed_or_false
            .decisive
            .expect("the false left aggregate is selected in the disjunction");
        assert!(decisive.aggregate.is_some());
        assert_eq!(decisive.position, Some(0));

        let composed_nested = run_trace_subject_clause(request(
            "ComposedNested",
            copy_type(&counter),
            copy_values(&each_samples),
        ))
        .expect("valid nested formula reports");
        assert!(matches!(
            composed_nested.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 0 })
        ));
        let decisive = composed_nested
            .decisive
            .expect("recursive descent reaches the nested false aggregate");
        assert!(decisive.aggregate.is_some());
        assert_eq!(decisive.position, Some(0));

        let reverse_or =
            run_trace_subject_clause(request("ComposedOrReverse", counter, each_samples))
                .expect("valid reverse-order disjunction reports");
        assert!(matches!(
            reverse_or.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Violated { at: 0 })
        ));
        assert!(
            reverse_or.decisive.is_none(),
            "the false left holds atom precedes the right aggregate"
        );
    }

    #[ix_trace_rs::trace("TC-840", "FR-330-AC-17")]
    #[test]
    fn trace_subject_refuses_malformed_and_unsupported_requests_before_evaluation() {
        let (counter, other) = checked_types();
        let ValueType::Composite(key) = &counter else {
            unreachable!("Counter is a record")
        };
        let valid = Vec::from([0, 1, 2].map(|level| sample(key.clone(), level)));
        let ValueType::Composite(other_key) = &other else {
            unreachable!("Other is a record")
        };
        let other_samples = [0, 1, 2]
            .map(|level| sample(other_key.clone(), level))
            .into();
        let requests = [
            request("A", copy_type(&counter), Vec::new()),
            request("A", copy_type(&counter), vec![Value::Boolean(true)]),
            request("A", other, other_samples),
            request("Infinite", copy_type(&counter), copy_values(&valid)),
        ];
        for request in requests {
            let name = request.name.clone();
            let report = run_trace_subject_clause(request).expect("request reports");
            assert_eq!(
                report.disposition.stage(),
                super::super::ClauseRunStage::Admit,
                "{name}: {:?}",
                report.disposition
            );
            assert_eq!(report.disposition.category().as_str(), "refusal");
            assert_eq!(report.usage.admission_consumed, Default::default());
        }
        let missing = run_trace_subject_clause(request("Absent", counter, valid))
            .expect("well-formed request reports");
        assert_eq!(
            missing.disposition.stage(),
            super::super::ClauseRunStage::Select
        );
        assert!(matches!(
            missing.disposition,
            ClauseDisposition::MissingName { .. }
        ));
    }

    #[ix_trace_rs::trace("TC-840", "FR-330-AC-17", "FR-267-AC-38")]
    #[test]
    fn trace_subject_evaluates_record_clauses_without_aggregates() {
        let (counter, _) = checked_types();
        let ValueType::Composite(key) = &counter else {
            unreachable!("Counter is a record")
        };
        let samples = Vec::from([1, 2, 3].map(|level| sample(key.clone(), level)));
        let report = run_trace_subject_clause(request("Plain", counter, samples))
            .expect("valid record trace reports");
        assert!(matches!(
            report.disposition,
            ClauseDisposition::Temporal(super::super::TemporalVerdict::Holds)
        ));
        assert!(report.decisive.is_none());
        let binding = report.binding.expect("a compiled run binds");
        let claim = binding.claim.expect("the clause is declared");
        assert_eq!(&*binding.package_id.name, "fixture");
        let lock = serde_json::to_value(&binding.package_id.lock).expect("the lock serializes");
        assert_eq!(
            lock["sources"],
            serde_json::json!([{"authority": "agent-ix", "identity": "trace-subject-test"}])
        );
        assert_eq!(
            lock["edition"],
            serde_json::json!({"role": "edition",
                "definition": {"authority": "agent-ix", "identity": "ix:native"}})
        );
        assert_eq!(
            lock["profile_selections"],
            serde_json::json!([{"role": "temporal_profile", "definition": {
                "authority": "agent-ix",
                "identity": "filament.temporal.event-position.false-extension/v1"}}])
        );
        assert_eq!(claim.node().package(), "fixture");
        assert_eq!(claim.origin().role().as_str(), "claim");
    }

    #[ix_trace_rs::trace("TC-840", "FR-330-AC-17")]
    #[test]
    fn trace_subject_refuses_model_subject_without_aggregate_as_non_record() {
        let (text, packages, subject) = model_subject();
        let request = TraceSubjectClauseRequest {
            source: source(&text),
            package_name: "fixture".to_owned(),
            packages,
            dependencies: fsl_replay_spine::spine::DependencyInput::default(),
            name: "ModelPlain".to_owned(),
            subject,
            samples: vec![Value::Boolean(true)],
            limits: fsl_replay_spine::spine::SpineLimits::default(),
            accounting: fsl_replay_base::test_support::scalar_limits(),
            cancel: Cancel::new(),
        };
        let report = run_trace_subject_clause(request).expect("request reports");
        assert_eq!(
            report.disposition.stage(),
            super::super::ClauseRunStage::Admit
        );
        assert_eq!(report.disposition.category().as_str(), "refusal");
        assert_eq!(report.usage.admission_consumed, Default::default());
    }
}

#[cfg(test)]
mod deep_formula_tests {
    use super::*;
    use ix_trace_rs::trace;

    /// FR-356-AC-5: `descend_false_formula` decides a 100,000-deep `and`
    /// chain on a 512 KiB stack, and short-circuits an `or` chain.
    #[trace("FR-356-AC-5")]
    #[test]
    fn descend_false_formula_walks_a_deep_formula_on_a_small_stack() {
        const LEVELS: usize = 100_000;
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                // Node 0 is a constant (unknown to the walk); node `n` is
                // `and(n - 1, 0)`, so the walk goes LEVELS deep to the left.
                let mut nodes = vec![FormulaNode::Constant(true)];
                for at in 1..=LEVELS {
                    nodes.push(FormulaNode::And(
                        SourceFormulaNodeId::from_arena_index(at - 1),
                        SourceFormulaNodeId::from_arena_index(0),
                    ));
                }
                let root = SourceFormulaNodeId::from_arena_index(LEVELS);
                let decision = descend_false_formula(&nodes, root, 0, &BTreeMap::new());
                assert_eq!(decision, FormulaDecision::Unknown);
            })
            .expect("the thread starts")
            .join()
            .expect("the walk does not overflow the stack");
    }
}

#[cfg(test)]
mod shared_outcome_tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::sync::Arc;

    #[test]
    #[trace("FR-330-AC-17", "FSpec-FR-331-AC-87")]
    fn trace_subject_moves_the_original_shared_incomplete_cause() {
        let original = fsl_foundation::semantic_incomplete::RetainedSemanticIncomplete::admit(
            Box::new(fsl_eval::semantic_incomplete::snapshot(Box::new(
                filament_semantic_value::incomplete::UnavailableObservation::new(3),
            ))),
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("retain the fixture family cause");
        let verdict = map_outcome(
            TemporalOutcome::FamilyIncompleteShared(Arc::clone(&original)),
            None,
        );
        assert_eq!(
            verdict.category(),
            filament_semantic_value::catalog::Category::Incomplete
        );
        let super::super::TemporalVerdict::SharedFamilyIncomplete(actual) = verdict else {
            panic!("the shared cause must remain a semantic incomplete stop");
        };
        assert!(Arc::ptr_eq(&actual, &original));
        assert_eq!(actual.occurrence_index, Some(3));
        assert!(matches!(
            actual.fields,
            fsl_foundation::semantic_incomplete::IncompleteFields::Unprojected
        ));
    }
}
