// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed projections of producer results that are not package or node views.

use alloc::{string::String, vec::Vec};
use core::fmt::Write as _;
use filament_exact::{Bounds, Cancel, Stop, StorageBudget};
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::{diagnostic::StageFailure, source::provenance::SourceRegion};
use fsl_package_base::Emission;

use crate::query::OmittedEntry;
use crate::{check_cancel, EntryBudget, InspectCause};
#[cfg(test)]
use crate::{InspectLimits, View};
#[cfg(test)]
use fsl_foundation::diagnostic::Staged;

/// An outcome document and source loci resolved from its producing values.
#[derive(Clone, Debug)]
pub(crate) struct OutcomeView<'a> {
    /// The typed terminal document.
    pub document: &'a fsl_replay::OutcomeDocument,
    /// The document's loci and their corresponding source regions.
    pub loci: Vec<(Option<fsl_replay::OutcomeLocus>, Vec<SourceRegion>)>,
}

/// A bounded identity read can stop independently of an inspection refusal.
pub(crate) enum OutcomeViewFailure {
    /// The input or configured view bound was refused.
    Stage(StageFailure<InspectCause>),
    /// Bounded identity rendering stopped.
    Stop(Stop),
}

impl From<StageFailure<InspectCause>> for OutcomeViewFailure {
    fn from(value: StageFailure<InspectCause>) -> Self {
        Self::Stage(value)
    }
}

impl From<Stop> for OutcomeViewFailure {
    fn from(value: Stop) -> Self {
        Self::Stop(value)
    }
}

/// Inspect an outcome while retaining loci from its typed document.
#[cfg(test)]
pub(crate) fn inspect_outcome<'a>(
    document: &'a fsl_replay::OutcomeDocument,
    occurrence_keys: &[Option<OccurrenceKey>],
    emission: Option<&'a fsl_package_base::Emission>,
    limits: InspectLimits,
    cancel: &Cancel,
) -> Result<Staged<View<'a>>, OutcomeViewFailure> {
    let mut budget = EntryBudget::new(limits);
    let fixture = fsl_replay::test_support::prelude::FixtureContext::new();
    outcome_view(
        document,
        occurrence_keys,
        emission,
        &mut budget,
        cancel,
        fixture.bounds(),
        fixture.storage(),
    )
    .map(|view| Staged::new(View::Outcome(view)))
}

/// The outcome view; a locus past the bound of `budget` keeps its encoded
/// form and loses its resolved regions, and joins the frontier.
pub(crate) fn outcome_view<'a>(
    document: &'a fsl_replay::OutcomeDocument,
    occurrence_keys: &[Option<OccurrenceKey>],
    emission: Option<&'a fsl_package_base::Emission>,
    budget: &mut EntryBudget,
    cancel: &Cancel,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<OutcomeView<'a>, OutcomeViewFailure> {
    check_cancel(cancel)?;
    if occurrence_keys.len() != document.diagnostics().len() {
        return Err(StageFailure::Refused(InspectCause::IncompatibleSelection {
            selector: String::from("outcome"),
        })
        .into());
    }
    let mut projected = Vec::with_capacity(occurrence_keys.len());
    for (index, (diagnostic, occurrence_key)) in document
        .diagnostics()
        .iter()
        .zip(occurrence_keys)
        .enumerate()
    {
        check_cancel(cancel)?;
        let kept = budget.admit(cancel, || {
            OmittedEntry::named("locus", alloc::format!("diagnostic {index}"))
        })?;
        let encoded_locus = diagnostic.locus().cloned();
        if !kept {
            projected.push((encoded_locus, Vec::new()));
            continue;
        }
        let regions = match (encoded_locus.as_ref(), occurrence_key.as_ref()) {
            (Some(fsl_replay::OutcomeLocus::Region { source, start, end }), None) => {
                vec![
                    SourceRegion::new(source.clone(), *start, *end).map_err(|_| {
                        StageFailure::<InspectCause>::Refused(InspectCause::SourceCorrespondence {
                            selector: String::from("outcome region"),
                        })
                        .into()
                    })?,
                ]
            }
            (Some(fsl_replay::OutcomeLocus::Occurrence { occurrence }), Some(key)) => {
                let node_text =
                    fsl_foundation::node_wire::node_key_to_text(key.node(), bounds, storage)?;
                if !occurrence_text_matches(occurrence, node_text.as_str(), key) {
                    return Err(StageFailure::Refused(InspectCause::IncompatibleSelection {
                        selector: String::from("outcome occurrence identity mismatch"),
                    })
                    .into());
                }
                let Some(emission) = emission else {
                    return Err(StageFailure::Refused(InspectCause::SourceCorrespondence {
                        selector: String::from("outcome occurrence"),
                    })
                    .into());
                };
                match Emission::source_map(emission).regions(key) {
                    Some(regions) => regions.to_vec(),
                    None => {
                        return Err(StageFailure::Refused(InspectCause::SourceCorrespondence {
                            selector: String::from("outcome occurrence"),
                        })
                        .into());
                    }
                }
            }
            (Some(fsl_replay::OutcomeLocus::Occurrence { occurrence }), None) => {
                return Err(StageFailure::Refused(InspectCause::SourceCorrespondence {
                    selector: occurrence.clone(),
                })
                .into());
            }
            (Some(fsl_replay::OutcomeLocus::Artifact { .. }), None)
            | (Some(fsl_replay::OutcomeLocus::Located { .. }), None)
            | (Some(fsl_replay::OutcomeLocus::ImportedLocated { .. }), None)
            | (Some(fsl_replay::OutcomeLocus::Input { .. }), None)
            | (Some(fsl_replay::OutcomeLocus::Document { .. }), None)
            | (None, None) => Vec::new(),
            (Some(fsl_replay::OutcomeLocus::Region { .. }), Some(_))
            | (Some(fsl_replay::OutcomeLocus::Artifact { .. }), Some(_))
            | (Some(fsl_replay::OutcomeLocus::Located { .. }), Some(_))
            | (Some(fsl_replay::OutcomeLocus::ImportedLocated { .. }), Some(_))
            | (Some(fsl_replay::OutcomeLocus::Input { .. }), Some(_))
            | (Some(fsl_replay::OutcomeLocus::Document { .. }), Some(_))
            | (None, Some(_)) => {
                return Err(StageFailure::Refused(InspectCause::IncompatibleSelection {
                    selector: String::from("outcome occurrence key does not match its typed locus"),
                })
                .into());
            }
        };
        for _ in &regions {
            budget.charge(cancel)?;
        }
        projected.push((encoded_locus, regions));
    }
    Ok(OutcomeView {
        document,
        loci: projected,
    })
}

/// Compare the legacy occurrence spelling without allocating an unbounded
/// formatted copy of its structural key.
fn occurrence_text_matches(actual: &str, node: &str, key: &OccurrenceKey) -> bool {
    struct Matcher<'a> {
        actual: &'a str,
        offset: usize,
        matches: bool,
    }

    impl core::fmt::Write for Matcher<'_> {
        fn write_str(&mut self, part: &str) -> core::fmt::Result {
            if !self.matches {
                return Ok(());
            }
            let Some(end) = self.offset.checked_add(part.len()) else {
                self.matches = false;
                return Ok(());
            };
            if self.actual.get(self.offset..end) != Some(part) {
                self.matches = false;
            } else {
                self.offset = end;
            }
            Ok(())
        }
    }

    let mut matcher = Matcher {
        actual,
        offset: 0,
        matches: true,
    };
    let _ = write!(
        matcher,
        "({}, {}, {})",
        node,
        key.origin().role().as_str(),
        key.origin().ordinal()
    );
    matcher.matches && matcher.offset == actual.len()
}

/// One named assignment in a scalar counterexample.
#[derive(Clone, Debug)]
pub(crate) struct AssignmentView<'a> {
    /// The declared parameter name.
    pub parameter: &'a str,
    /// Zero-based position in the declared function parameter order.
    pub declaration_order: usize,
    /// The parameter's checked wire identity.
    pub identity: &'a filament_exact::NodeKey,
    /// The typed assignment value.
    pub value: &'a fsl_replay::WitnessValue,
}

/// A counterexample with names resolved through its checked function site.
#[derive(Clone, Debug)]
pub(crate) struct CounterexampleView<'a> {
    /// The function's checked qualified name.
    pub function: &'a fsl_replay::QualifiedName,
    /// Assignments in producer order, named by declared parameter.
    pub assignments: Vec<AssignmentView<'a>>,
    /// The producer's certification label, where one applies.
    pub certification: Option<fsl_replay::Certification>,
}

/// Inspect scalar assignments against a checked function signature.
#[cfg(test)]
pub(crate) fn inspect_counterexample<'a>(
    function: &'a fsl_replay::QualifiedName,
    site: &'a fsl_replay::FunctionSite,
    assignments: &'a [fsl_replay::CanonicalAssignment],
    certification: Option<fsl_replay::Certification>,
    limits: InspectLimits,
    cancel: &Cancel,
) -> Result<Staged<View<'a>>, StageFailure<InspectCause>> {
    let mut budget = EntryBudget::new(limits);
    counterexample_view(
        function,
        site,
        assignments,
        certification,
        &mut budget,
        cancel,
    )
    .map(|view| Staged::new(View::Counterexample(view)))
}

/// The counterexample view; an assignment past the bound of `budget` is left
/// out and joins the frontier.
pub(crate) fn counterexample_view<'a>(
    function: &'a fsl_replay::QualifiedName,
    site: &'a fsl_replay::FunctionSite,
    assignments: &'a [fsl_replay::CanonicalAssignment],
    certification: Option<fsl_replay::Certification>,
    budget: &mut EntryBudget,
    cancel: &Cancel,
) -> Result<CounterexampleView<'a>, StageFailure<InspectCause>> {
    check_cancel(cancel)?;
    let mut named = Vec::with_capacity(assignments.len());
    for assignment in assignments {
        let Some((declaration_order, (name, _))) = site
            .parameters
            .iter()
            .enumerate()
            .find(|(_, (_, id))| *id == assignment.parameter)
        else {
            return Err(StageFailure::Refused(InspectCause::IncompatibleSelection {
                selector: String::from("counterexample"),
            }));
        };
        if !budget.admit(cancel, || OmittedEntry::named("assignment", name.as_str()))? {
            continue;
        }
        named.push(AssignmentView {
            parameter: name.as_str(),
            declaration_order,
            identity: &assignment.parameter,
            value: &assignment.value,
        });
    }
    Ok(CounterexampleView {
        function,
        assignments: named,
        certification,
    })
}

/// A position of a temporal trace, retaining its snapshot identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TracePositionView<'a> {
    /// Zero-based position.
    pub position: usize,
    /// The typed snapshot identity.
    pub state: &'a fsl_semantics::model::observation::DocumentRef,
}

/// A finite trace or lasso with the producer's decision position.
#[derive(Clone, Debug)]
pub(crate) struct TraceView<'a> {
    /// The typed finite or lasso shape.
    pub shape: fsl_eval::temporal::TemporalTrace,
    /// Positions in source order, including repeated state identities.
    pub positions: Vec<TracePositionView<'a>>,
    /// The loop entry, absent for finite traces.
    pub loop_start: Option<usize>,
    /// The deciding position, when the producer recorded one.
    pub deciding_position: Option<usize>,
}

/// Inspect a supplied trace without executing or monitoring it.
#[cfg(test)]
pub(crate) fn inspect_trace<'a>(
    shape: fsl_eval::temporal::TemporalTrace,
    states: &'a [fsl_semantics::model::observation::DocumentRef],
    deciding_position: Option<fsl_eval::temporal::TemporalPosition>,
    limits: InspectLimits,
    cancel: &Cancel,
) -> Result<Staged<View<'a>>, StageFailure<InspectCause>> {
    let mut budget = EntryBudget::new(limits);
    trace_view(shape, states, deciding_position, &mut budget, cancel)
        .map(|view| Staged::new(View::Trace(view)))
}

/// The trace view; a position past the bound of `budget` is left out and
/// joins the frontier, while the shape and loop start stay.
pub(crate) fn trace_view<'a>(
    shape: fsl_eval::temporal::TemporalTrace,
    states: &'a [fsl_semantics::model::observation::DocumentRef],
    deciding_position: Option<fsl_eval::temporal::TemporalPosition>,
    budget: &mut EntryBudget,
    cancel: &Cancel,
) -> Result<TraceView<'a>, StageFailure<InspectCause>> {
    check_cancel(cancel)?;
    if shape.represented() != u64::try_from(states.len()).ok()
        || deciding_position.is_some_and(|position| position.index() >= states.len() as u64)
    {
        return Err(StageFailure::Refused(InspectCause::IncompatibleSelection {
            selector: String::from("trace"),
        }));
    }
    let mut positions = Vec::with_capacity(states.len());
    for (position, state) in states.iter().enumerate() {
        if budget.admit(cancel, || {
            OmittedEntry::named("position", position.to_string())
        })? {
            positions.push(TracePositionView { position, state });
        }
    }
    let loop_start = match shape {
        fsl_eval::temporal::TemporalTrace::Finite { .. } => None,
        fsl_eval::temporal::TemporalTrace::Lasso { prefix, .. } => usize::try_from(prefix).ok(),
    };
    let deciding_position =
        deciding_position.and_then(|position| usize::try_from(position.index()).ok());
    Ok(TraceView {
        shape,
        positions,
        loop_start,
        deciding_position,
    })
}

/// A projection of retained states and transitions from a graph producer.
#[derive(Clone, Debug)]
pub(crate) struct StateGraphView<'a, S, T, F> {
    /// Retained states in producer order.
    pub states: Vec<RetainedNodeView<'a, S, F>>,
    /// Retained edges in producer order, including duplicates.
    pub transitions: Vec<&'a fsl_analyze::model_check::RetainedEdge<T>>,
    /// Distinct transition identities indexed by each edge's transition id.
    pub transition_identities: &'a [T],
    /// The producer's exact completion status.
    pub outcome: &'a fsl_eval::simulation::Outcome,
    /// Whether the producer stopped before exhausting the graph.
    pub partial: bool,
}

/// The inspection-visible portion of a retained state.
#[derive(Clone, Debug)]
#[allow(dead_code)]
pub(crate) struct RetainedNodeView<'a, S, F> {
    /// Live payload, when the producer has not released it.
    pub state: Option<&'a S>,
    /// Canonical state key bytes, absent when the producer retained only a
    /// fingerprint identity.
    pub key: Option<&'a [u8]>,
    /// Breadth-first depth.
    pub depth: usize,
    /// Findings recorded at this state.
    pub findings: &'a [F],
    /// Whether expansion completed.
    pub expanded: bool,
    /// First-discovery edge, absent for initial states.
    pub parent: Option<usize>,
}

/// Inspect a graph retained by an exploration; no exploration is rerun.
#[cfg(test)]
pub(crate) fn inspect_state_graph<'a, S, T, F, R>(
    exploration: Option<&'a fsl_analyze::model_check::GraphExploration<S, T, F, R>>,
    limits: InspectLimits,
    cancel: &Cancel,
) -> Result<Staged<View<'a, S, T, F>>, StageFailure<InspectCause>> {
    let mut budget = EntryBudget::new(limits);
    state_graph_view(exploration, &mut budget, cancel)
        .map(|view| Staged::new(View::StateGraph(view)))
}

/// The state-graph view; states, then transitions, past the bound of `budget`
/// are left out and join the frontier.
pub(crate) fn state_graph_view<'a, S, T, F, R>(
    exploration: Option<&'a fsl_analyze::model_check::GraphExploration<S, T, F, R>>,
    budget: &mut EntryBudget,
    cancel: &Cancel,
) -> Result<StateGraphView<'a, S, T, F>, StageFailure<InspectCause>> {
    let Some(exploration) = exploration else {
        return Err(StageFailure::Refused(
            InspectCause::UnavailableRetainedContent,
        ));
    };
    check_cancel(cancel)?;
    let mut states = Vec::with_capacity(exploration.graph.states().len());
    for (index, state) in exploration.graph.states().iter().enumerate() {
        if !budget.admit(cancel, || OmittedEntry::named("state", index.to_string()))? {
            continue;
        }
        states.push(RetainedNodeView {
            state: state.state.as_ref(),
            key: state.key.as_deref(),
            depth: state.depth,
            findings: &state.findings,
            expanded: state.expanded,
            parent: state.parent,
        });
    }
    let mut transitions = Vec::with_capacity(exploration.graph.edges().len());
    for (index, edge) in exploration.graph.edges().iter().enumerate() {
        if budget.admit(cancel, || {
            OmittedEntry::named("transition", index.to_string())
        })? {
            transitions.push(edge);
        }
    }
    let partial = !matches!(
        exploration.outcome,
        fsl_eval::simulation::Outcome::Exhaustive(_)
    );
    Ok(StateGraphView {
        states,
        transitions,
        transition_identities: exploration.graph.transitions(),
        outcome: &exploration.outcome,
        partial,
    })
}

/// The retained graph from an EN-1 model-check run.
#[derive(Clone, Debug)]
pub(crate) struct ModelCheckStateGraphView<'a> {
    /// Retained states in the producer's order.
    pub states: Vec<&'a fsl_analyze::model_check::GraphNode>,
    /// Retained transitions in the producer's order.
    pub transitions: Vec<&'a fsl_analyze::model_check::GraphEdge>,
    /// Distinct transition identities indexed by each edge's transition id.
    pub transition_identities: &'a [ModelTransition],
    /// Open nodes and their reasons, preserving the producer's partial frontier.
    pub open: &'a alloc::collections::BTreeMap<
        fsl_analyze::model_check::StateGraphNodeIndex,
        fsl_replay::OpenCause,
    >,
    /// The producer's original completion status.
    pub end: &'a fsl_replay::RunEnd,
    /// Whether the producer left any graph frontier open.
    pub partial: bool,
}

/// The model-check graph view; states, then transitions, past the bound of
/// `budget` are left out and join the frontier.
pub(crate) fn model_check_graph_view<'a>(
    run: Option<&'a fsl_analyze::model_check::StateGraphRun>,
    budget: &mut EntryBudget,
    cancel: &Cancel,
) -> Result<ModelCheckStateGraphView<'a>, StageFailure<InspectCause>> {
    let Some(run) = run else {
        return Err(StageFailure::Refused(
            InspectCause::UnavailableRetainedContent,
        ));
    };
    check_cancel(cancel)?;
    let mut states = Vec::with_capacity(run.graph.nodes.len());
    for (index, state) in run.graph.nodes.iter().enumerate() {
        if budget.admit(cancel, || OmittedEntry::named("state", index.to_string()))? {
            states.push(state);
        }
    }
    let mut transitions = Vec::with_capacity(run.graph.edges.len());
    for (index, edge) in run.graph.edges.iter().enumerate() {
        if budget.admit(cancel, || {
            OmittedEntry::named("transition", index.to_string())
        })? {
            transitions.push(edge);
        }
    }
    let partial = !run.graph.open.is_empty();
    Ok(ModelCheckStateGraphView {
        states,
        transitions,
        transition_identities: run.graph.transitions(),
        open: &run.graph.open,
        end: &run.graph.end,
        partial,
    })
}

#[cfg(test)]
mod tests {
    use filament_exact::Identifier;
    use fsl_foundation::{
        diagnostic::StageFailure,
        source::provenance::{RawSourceRef, SourceRegion},
    };
    use fsl_semantics::model::observation::DocumentRef;
    use ix_trace_rs::trace;

    use super::*;
    use crate::InspectLimits;

    fn snapshot(digest: u8) -> DocumentRef {
        DocumentRef {
            authority: String::from("tests"),
            identity: format!("snapshot-{digest}"),
        }
    }

    #[trace("TC-782", "FR-297-AC-4", "FR-297-AC-7")]
    #[test]
    fn finite_and_lasso_trace_projection_preserve_order_and_repeated_states() {
        let states = [snapshot(0), snapshot(1), snapshot(2), snapshot(2)];
        let result = inspect_trace(
            fsl_eval::temporal::TemporalTrace::Lasso {
                prefix: 2,
                loop_len: 2,
            },
            &states,
            Some(fsl_eval::temporal::TemporalPosition::new(1)),
            InspectLimits::default(),
            &Cancel::new(),
        )
        .expect("the four-position lasso is inspectable");
        let View::Trace(view) = result.value() else {
            panic!("trace request gives trace view");
        };
        assert_eq!(view.positions.len(), states.len());
        assert_eq!(view.positions[0].state, &states[0]);
        assert_eq!(view.positions[1].state, &states[1]);
        assert_eq!(view.positions[2].state, &states[2]);
        assert_eq!(view.positions[3].state, &states[3]);
        assert_eq!(view.loop_start, Some(2));
        assert_eq!(view.deciding_position, Some(1));
    }

    #[trace("TC-1168", "FR-297-AC-10")]
    #[test]
    fn trace_limit_reports_bound_plus_one_without_returning_a_view() {
        let states = [snapshot(1), snapshot(2)];
        let result = inspect_trace(
            fsl_eval::temporal::TemporalTrace::Finite { len: 2 },
            &states,
            None,
            InspectLimits {
                max_view_entries: 1,
            },
            &Cancel::new(),
        );
        assert!(matches!(
            result,
            Err(StageFailure::Limit(limit))
                if limit.setting() == fsl_foundation::setting::Setting::InspectMaxViewEntries
                    && limit.configured_bound() == 1
                    && limit.actual() == 2
        ));
    }

    #[trace("TC-782", "FR-297-AC-3")]
    #[test]
    fn counterexample_assignments_join_to_parameter_names_by_identity() {
        let function =
            fsl_replay::QualifiedName::new(vec![Identifier::new("seven").unwrap()]).unwrap();
        let source = b"language \"ix:native\" edition \"1-draft\";\n\
            profile v = \"filament.value.complete/v1\";\n\
            function seven using v(x: Int[0, 9], y: Int[0, 9]): Boolean pure { x < y }\n";
        let site = fsl_replay::call_site(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("tests", "inspect"),
            fsl_replay::CallSiteUnit::new(String::from("fixture"), "inspect.native", source),
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &fsl_replay::DependencyInput::default(),
            &fsl_replay::RequestClocks::default(),
            &function,
        )
        .expect("the source locates seven");
        let [(x_name, x), (y_name, y)] = site.site.parameters.as_slice() else {
            panic!("seven has two checked parameters");
        };
        assert_eq!(x_name.as_str(), "x");
        assert_eq!(y_name.as_str(), "y");
        let assignments = [
            fsl_replay::CanonicalAssignment {
                parameter: y.clone(),
                value: fsl_replay::WitnessValue::Integer(7),
            },
            fsl_replay::CanonicalAssignment {
                parameter: x.clone(),
                value: fsl_replay::WitnessValue::Integer(3),
            },
        ];
        let result = inspect_counterexample(
            &function,
            &site.site,
            &assignments,
            Some(fsl_replay::Certification::Trusted),
            InspectLimits::default(),
            &Cancel::new(),
        )
        .expect("the typed function site resolves the assignment");
        let View::Counterexample(view) = result.value() else {
            panic!("counterexample request gives counterexample view");
        };
        assert_eq!(view.function, &function);
        assert_eq!(view.assignments[0].parameter, "y");
        assert_eq!(view.assignments[0].identity, y);
        assert_eq!(view.assignments[1].parameter, "x");
        assert_eq!(view.assignments[1].identity, x);
        assert_eq!(view.certification, Some(fsl_replay::Certification::Trusted));
    }

    #[trace("TC-782", "FR-297-AC-4", "FR-297-AC-6")]
    #[test]
    fn outcome_region_locus_is_retained_without_source_bytes() {
        let source = RawSourceRef::new("tests", "source").unwrap();
        let region = SourceRegion::new(source.clone(), 4, 11).unwrap();
        let diagnostic = fsl_replay::OutcomeDiagnostic::new(
            Some("type-mismatch"),
            "ill_typed",
            Some(fsl_replay::OutcomeLocus::Region {
                source,
                start: 4,
                end: 11,
            }),
            "type mismatch",
        );
        let document = fsl_replay::OutcomeDocument::new(
            fsl_replay::Operation::Monitor,
            None,
            filament_semantic_value::catalog::Category::Refusal,
        )
        .with_diagnostics(vec![diagnostic]);
        let result = inspect_outcome(
            &document,
            &[None],
            None,
            InspectLimits::default(),
            &Cancel::new(),
        )
        .expect("a region locus needs no package source map");
        let View::Outcome(view) = result.value() else {
            panic!("outcome request gives outcome view");
        };
        assert_eq!(view.document.category(), document.category());
        assert_eq!(
            view.document.diagnostics()[0].cause(),
            Some("type-mismatch")
        );
        assert_eq!(view.document.diagnostics()[0].code(), "ill_typed");
        assert_eq!(view.loci[0].0, document.diagnostics()[0].locus().cloned());
        assert_eq!(view.loci[0].1, vec![region]);
    }

    #[test]
    #[trace("TC-3081", "FR-267-AC-33")]
    fn imported_source_locus_stays_byte_free_in_inspection() {
        let locus = fsl_replay::OutcomeLocus::ImportedLocated {
            file: "Invoice.model".to_owned(),
            source_identity: "ix://example/Invoice:Model_V1".to_owned(),
            span: serde_json::from_value(serde_json::json!({
                "start":{"line":17,"column":9},"end":{"line":21,"column":14}
            }))
            .unwrap(),
        };
        let document = fsl_replay::OutcomeDocument::new(
            fsl_replay::Operation::Check,
            None,
            filament_semantic_value::catalog::Category::Refusal,
        )
        .with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
            Some("unbounded-extent"),
            "unsupported_projection",
            Some(locus.clone()),
            "parameter n",
        )]);
        let result = inspect_outcome(
            &document,
            &[None],
            None,
            InspectLimits::default(),
            &Cancel::new(),
        )
        .unwrap();
        let View::Outcome(view) = result.value() else {
            panic!("an outcome view")
        };
        assert_eq!(view.loci[0].0.as_ref(), Some(&locus));
        assert!(
            view.loci[0].1.is_empty(),
            "no source region can be fabricated without bytes"
        );
    }

    #[test]
    fn input_and_document_loci_need_no_occurrence_key() {
        let loci = [
            fsl_replay::OutcomeLocus::Input {
                operand: "model.json".to_owned(),
                member: Some("checked-package.json".to_owned()),
                pointer: Some("/name".to_owned()),
            },
            fsl_replay::OutcomeLocus::Document {
                document: None,
                path: Some("request.json".to_owned()),
                member: Some("request".to_owned()),
                pointer: "/request/package/name".to_owned(),
                object: None,
            },
        ];
        for locus in loci {
            let document = fsl_replay::OutcomeDocument::new(
                fsl_replay::Operation::Replay,
                None,
                filament_semantic_value::catalog::Category::Refusal,
            )
            .with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
                None,
                "invalid_runtime_input",
                Some(locus.clone()),
                "fixture",
            )]);
            let result = inspect_outcome(
                &document,
                &[None],
                None,
                InspectLimits::default(),
                &Cancel::new(),
            )
            .expect("input and document loci do not require an occurrence map");
            let View::Outcome(view) = result.value() else {
                panic!("outcome request gives outcome view");
            };
            assert_eq!(view.loci[0].0.as_ref(), Some(&locus));
            assert!(view.loci[0].1.is_empty());
        }
    }
}
