// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-098 (ADR-013 O-26, C-13, TK-01; ADR-011 §2.1 E9, §4, §6.1): the
//! replay executor entry, [`replay`].
//!
//! It reads the request (FR-071), recompiles the one source unit the
//! package reference names through the spine ([`fsl_replay_spine::spine::parse`],
//! S1 to S4) from the byte provision, selects the function by
//! its `QualifiedName` in the recompiled package's declarations, joins the
//! replay source's arguments to the function's parameters by parameter node
//! id (an id names a parameter only by lookup in the recompiled
//! package), calls it through S6a (`CheckedPackage::call`) and
//! settles the verdict against the counterexample's. No `CheckedPackage` is
//! built from wire bytes, and nothing is read from a path, environment
//! variable or search location.
//!
//! Every failure before a verdict is a [`ReplayRefusal`], and no partial
//! result accompanies it. A replay that runs and disagrees with the
//! counterexample, including an S6a outcome that completed no value,
//! settles `inconclusive` with its typed cause and is never repaired
//! ([`fsl_replay_base::result::ReplayResult`]).

use fsl_replay_base::request::ByteProvisionExt as _;
use fsl_replay_base::result::ReplayResultExt as _;
use fsl_replay_base::witness::WitnessExt as _;
use filament_checked::model::capability::Capability;
use filament_checked::model::temporal::CheckedInterval;
use filament_eval::CallFailure;
use filament_eval::FamilyOutcome;
use filament_exact::{Cancel, LimitKind, Meter, NodeKey, Outcome, ScalarLimits, Value, ValueType};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::supplied_stop::{SuppliedFailure, SuppliedRun};
use filament_semantic_value::value_path::{
    InvocationBinding, InvocationIdentity, RuntimeValuePath, ValuePathSubject,
};
use fsl_eval::temporal::{evaluate_observed, TemporalPosition, TemporalTrace};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::Code;
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;

use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_certificate_check::hybrid_replay::{
    exact_replay, static_replay, ExactGap, ExactRecord, ExactReplay, HybridCounterexample,
    HybridCounterexampleKind, HybridReplayMeter, HybridReplayRefusal, ReplayRecord,
};

use fsl_replay_base::limits::CallerLimits;
use fsl_replay_base::request::ReplayRequestRefusal;
use fsl_replay_certificate_check::request::ReplayRequest;
#[cfg(test)]
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
use fsl_replay_base::result::{
    EvaluatedValue, HybridReplayRecord, HybridReplayResult, HybridReplaySettlement, InputArmResult,
    ObservedTemporalResult, ReplayResult, ReplayResultVerdict, WitnessArmResult, WitnessCheck,
};
use fsl_replay_base::shared_wire::LocatedReason;
use fsl_replay_base::target::{ReplayEntry, ReplayTarget, TargetMember};
use fsl_replay_base::result::ReplaySource;
use fsl_replay_base::witness::{
    EnvelopeSource, WitnessBinding, WitnessValue, WitnessValueType,
};
use argument::Stopped;
use filament_exact::Identifier;
use filament_semantic_value::catalog::Category;
use fsl_foundation::QualifiedName;

use fsl_package_base::ObligationIdentity;
use fsl_semantics::model::observation::{
    admit_trace_snapshot, population_universe_for, AdmissionFailure, DocumentRef,
};
use std::collections::BTreeSet;

use fsl_replay_spine::spine::call_site::value_identity::{callable_parameter_keys, declaration_occurrence};
pub(crate) mod argument;
mod object_environment;

pub(crate) mod composite_domain;
pub(crate) mod composite_site;
pub(crate) mod operator_parity;
pub(crate) mod parity_identity;
pub(crate) use fsl_replay_certificate_check::execute::recompile;
#[cfg(test)]
pub(crate) use recompile::{spine_run_count, run_spine_with_temporal_selections_and_execution_points, SpineUnit};
pub(crate) use fsl_replay_certificate_check::execute::recompile::{
    recompile, request_limits, Declaring, Recompiled,
};
use fsl_replay_certificate_check::execute::recompile::{
    recompile_with_temporal_selections_and_counter, NoopParseCallCounter, ParseCallCounter,
};
pub(crate) use fsl_replay_certificate_check::execute::refusal;
pub use parity_identity::process_provider_obligation;
pub use parity_identity::{
    parity_obligation, BoundEntries, Domain, ParityArgument, ParityPreimage,
};
pub use refusal::ReplayRefusal;
pub(crate) use refusal::causes::{
    ClauseIdentityMismatch, FrameIdentityMismatch, MalformedOperationReason,
    ObjectEnvironmentFailure, PackageReadRefusal, ParityBoundRefusal, ScalarIdentityMismatch,
    Unresolved,
};
pub(crate) mod scalar_site;
pub use operator_parity::{replay_operator_parity, OperatorParityReport, OperatorParityResult};

mod value_parity;
pub use value_parity::{replay_value_parity, ValueParityReport, ValueParityResult};

mod state_clause;
pub use state_clause::{
    clone_witness_with_funding, separating_records_equal_with_funding, separation_refusal,
};
pub use state_clause::{separate, settle_separation, stopped_reason, SeparationOutcome};

/// FR-531 producer-side handoff mapping for identity-row admission.
#[implements("FR-531-AC-61")]
fn producer_handoff_identities_refusal(
    refusal: fsl_package::IdentityFileRefusal,
    budget: &filament_contract_model::NativeJoinBudget,
) -> ReplayRefusal {
    match refusal {
        fsl_package::IdentityFileRefusal::Native(error) => producer_native_join_refusal(
            fsl_package_base::NativeJoinFailure::from(error),
            budget,
            "handoff-identities-admit",
        ),
        fsl_package::IdentityFileRefusal::Rows(error) => producer_native_join_refusal(
            fsl_package_base::NativeJoinFailure::Rows(error),
            budget,
            "handoff-identities-admit",
        ),
        _ => refusal::fault("handoff-identities-admit"),
    }
}

/// FR-531 producer-side handoff mapping for dependency joins.
#[implements("FR-531-AC-61")]
fn producer_handoff_join_refusal(
    refusal: fsl_package_base::DependencyJoinRefusal,
    budget: &filament_contract_model::NativeJoinBudget,
) -> ReplayRefusal {
    match refusal {
        fsl_package_base::DependencyJoinRefusal::Name { .. } => {
            ReplayRefusal::PackageRead(PackageReadRefusal::Malformed)
        }
        fsl_package_base::DependencyJoinRefusal::Native(failure) => {
            producer_native_join_refusal(failure, budget, "handoff-supply-joins")
        }
    }
}

fn producer_native_join_refusal(
    failure: fsl_package_base::NativeJoinFailure,
    budget: &filament_contract_model::NativeJoinBudget,
    invariant: &'static str,
) -> ReplayRefusal {
    match failure.with_budget(budget).limit() {
        Some(limit) => ReplayRefusal::Recompile {
            refusal: Box::new(fsl_replay_spine::spine::CompileRefusal::Limit(limit.clone())),
            pointer: None,
        },
        None => refusal::fault(invariant),
    }
}

/// ADR-013 C-13: settle the selected predicate's replayed verdict. A
/// counterexample replay has a proved `violation` verdict; a claim-free
/// nullary plain call uses its completed value as the claim and replayed
/// verdict. `false` is `violation`, `true` is `success`, and an S6a outcome
/// that completed no value is its own category, which never agrees.
///
/// FR-063 seam: adding a `FamilyOutcome` variant with no arm here fails
/// `--cfg seam_probe` with `E0004`; FR-063-AC-7's `#[deny(...)]` closes the
/// wildcard-arm escape the probe alone cannot see.
///
/// # Function selection (TC-166)
///
/// FR-062-AC-10, FR-065-AC-6: the request selects its function by a typed
/// [`QualifiedName`], resolved against the recompiled package's own
/// declarations; a name that resolves to none refuses
/// [`ReplayRefusal::UnknownFunction`]. No entry takes a bare `&str` in its
/// place: this request, which differs from the one after it only in its
/// `replay_target` line, does not compile.
///
/// ```compile_fail,E0308
/// # use filament_exact::{Identifier, NodeKey, PathSegment, ScalarLimits};
/// # use filament_semantic_value::value_path::{InvocationDocumentRef, ObservationIdentity};
/// # use fsl_foundation::{QualifiedName, SourceIdentity};
/// # use fsl_replay_base::bounds::ReplayLimits;
/// # use fsl_replay_base::request::{ReplayPackage, StateEnvironment};
/// # use fsl_replay_base::target::RequestTargetWire;
/// # use fsl_replay_base::result::ReplaySource;
/// # use fsl_replay_base::witness::{CanonicalAssignment, WitnessValue};
/// # use fsl_replay_certificate_check::request::decoder::{decode, ReplayRequestWire};
/// # use fsl_replay_engine::execute::{replay, ReplayJob};
/// # use fsl_replay_engine::spine::call_site;
/// # use fsl_replay_spine::spine::call_site::CallSiteUnit;
/// # use fsl_replay_spine::spine::{DependencyInput, RequestClocks};
/// # let unit = "language \"ix:native\" edition \"1-draft\";\n\
/// #     profile v = \"filament.value.complete/v1\";\n\
/// #     function small using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";
/// # let small = QualifiedName::new(vec![Identifier::new("small").unwrap()]).unwrap();
/// # let parser = fsl_cst::ParserContext::new();
/// # let site = call_site(
/// #     &parser,
/// #     SourceIdentity::new("a", "u"),
/// #     CallSiteUnit::new("fixture", "u", unit.as_bytes()),
/// #     &fsl_semantics::model::intake::ModelPackageInput::new(),
/// #     &DependencyInput::default(),
/// #     &RequestClocks::default(),
/// #     &small,
/// # )
/// # .unwrap();
/// # let unlimited = ScalarLimits {
/// #     integer_bits: u64::MAX,
/// #     decimal_digits: u64::MAX,
/// #     scale_expansion: u64::MAX,
/// #     text_input_bytes: u64::MAX,
/// #     text_scalars: u64::MAX,
/// #     normalized_scalars: u64::MAX,
/// #     unit_edges: u64::MAX,
/// #     value_occurrences: u64::MAX,
/// #     work_units: u64::MAX,
/// #     result_units: u64::MAX,
/// #     projection_bytes: u64::MAX,
/// # };
/// # let key = site.site.declaration.clone();
/// # let invocation_document = br#"{"format":"filament.state.invocation/v1","identity":{"authority":"test","identity":"ix://test/invocation","revision_namespace":"test-revisions","revision":"test-revision-1"},"context":"test/context","operation":"small","self":null,"pre":{"identity":{"authority":"test","identity":"ix://test/pre"}},"parameters":{},"post":{"identity":{"authority":"test","identity":"ix://test/post"}},"result":null,"created":[],"deleted":[]}"#.to_vec();
/// # let pre_snapshot = br#"{"format":"filament.state.snapshot/v1","identity":{"authority":"test","identity":"ix://test/pre"},"observation":"pre","invocation":{"authority":"test","identity":"ix://test/invocation"},"populations":[]}"#.to_vec();
/// let wire = ReplayRequestWire {
///     certificate: None,
///     replay_target: RequestTargetWire::function("small", key),
///     invocation: Some(InvocationDocumentRef {
///         authority: "test".to_owned(),
///         identity: "ix://test/invocation".to_owned(),
///         revision_namespace: "test-revisions".to_owned(),
///         revision: "test-revision-1".to_owned(),
///     }),
///     observation: Some(ObservationIdentity {
///         authority: "test".to_owned(),
///         identity: "ix://test/pre".to_owned(),
///     }),
///     source_invocation: Some(InvocationDocumentRef {
///         authority: "test".to_owned(),
///         identity: "ix://test/invocation".to_owned(),
///         revision_namespace: "test-revisions".to_owned(),
///         revision: "test-revision-1".to_owned(),
///     }),
/// #   profile_selections: vec![],
/// #   package: ReplayPackage::read(&site.package, ReplayLimits::default().input_bytes).unwrap(),
/// #   dependencies: Vec::new(),
/// #   source: ReplaySource::Input(vec![CanonicalAssignment {
/// #       parameter: site.site.parameters[0].1.clone(),
/// #       value: WitnessValue::Integer(7),
/// #   }]),
/// #   obligation_identity: fsl_package_base::ObligationIdentity::new(NodeKey::new("fixture", vec![filament_exact::PathSegment::Text("0".to_owned())], 0).unwrap(), None, 0),
/// #   backend: "kani-backend-1".to_owned(),
/// #   state_environment: StateEnvironment::new(vec![]),
/// #   accounting_limits: unlimited,
/// #   stage_limits: std::collections::BTreeMap::new(),
/// #   supplied_limits: None,
/// #   object_environment: None,
/// #   declared_domains: Vec::new(),
/// #   byte_provision: vec![
/// #       ("a".to_owned(), "u".to_owned(), unit.as_bytes().to_vec()),
/// #   ],
/// #   documents: vec![invocation_document, pre_snapshot],
///     // ...every other member names the proved package and its input.
/// };
/// # let mut output_admission = fsl_foundation::budget::OutputAdmission::new(
/// #     fsl_foundation::budget::OutputAdmissionLimits {
/// #         work_units: u64::MAX,
/// #         output_bytes: u64::MAX,
/// #     },
/// # );
/// let replayed = replay(ReplayJob::new(
///     decode(wire, ReplayLimits::default()),
///     &fsl_semantics::model::intake::ModelPackageInput::new(),
///     ReplayLimits::default(),
///     &mut output_admission,
/// ));
/// assert!(replayed.is_ok(), "{replayed:?}");
/// ```
///
/// The same request selecting `small` by its `QualifiedName` compiles and
/// replays:
///
/// ```
/// # use filament_exact::{Identifier, NodeKey, PathSegment, ScalarLimits};
/// # use filament_semantic_value::value_path::{InvocationDocumentRef, ObservationIdentity};
/// # use fsl_foundation::{QualifiedName, SourceIdentity};
/// # use fsl_replay_base::bounds::ReplayLimits;
/// # use fsl_replay_base::request::{ReplayPackage, StateEnvironment};
/// # use fsl_replay_base::target::RequestTargetWire;
/// # use fsl_replay_base::result::ReplaySource;
/// # use fsl_replay_base::witness::{CanonicalAssignment, WitnessValue};
/// # use fsl_replay_certificate_check::request::decoder::{decode, ReplayRequestWire};
/// # use fsl_replay_engine::execute::{replay, ReplayJob};
/// # use fsl_replay_engine::spine::call_site;
/// # use fsl_replay_spine::spine::call_site::CallSiteUnit;
/// # use fsl_replay_spine::spine::{DependencyInput, RequestClocks};
/// # let unit = "language \"ix:native\" edition \"1-draft\";\n\
/// #     profile v = \"filament.value.complete/v1\";\n\
/// #     function small using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";
/// # let small = QualifiedName::new(vec![Identifier::new("small").unwrap()]).unwrap();
/// # let parser = fsl_cst::ParserContext::new();
/// # let site = call_site(
/// #     &parser,
/// #     SourceIdentity::new("a", "u"),
/// #     CallSiteUnit::new("fixture", "u", unit.as_bytes()),
/// #     &fsl_semantics::model::intake::ModelPackageInput::new(),
/// #     &DependencyInput::default(),
/// #     &RequestClocks::default(),
/// #     &small,
/// # )
/// # .unwrap();
/// # let unlimited = ScalarLimits {
/// #     integer_bits: u64::MAX,
/// #     decimal_digits: u64::MAX,
/// #     scale_expansion: u64::MAX,
/// #     text_input_bytes: u64::MAX,
/// #     text_scalars: u64::MAX,
/// #     normalized_scalars: u64::MAX,
/// #     unit_edges: u64::MAX,
/// #     value_occurrences: u64::MAX,
/// #     work_units: u64::MAX,
/// #     result_units: u64::MAX,
/// #     projection_bytes: u64::MAX,
/// # };
/// # let key = site.site.declaration.clone();
/// # let invocation_document = br#"{"format":"filament.state.invocation/v1","identity":{"authority":"test","identity":"ix://test/invocation","revision_namespace":"test-revisions","revision":"test-revision-1"},"context":"test/context","operation":"small","self":null,"pre":{"identity":{"authority":"test","identity":"ix://test/pre"}},"parameters":{},"post":{"identity":{"authority":"test","identity":"ix://test/post"}},"result":null,"created":[],"deleted":[]}"#.to_vec();
/// # let pre_snapshot = br#"{"format":"filament.state.snapshot/v1","identity":{"authority":"test","identity":"ix://test/pre"},"observation":"pre","invocation":{"authority":"test","identity":"ix://test/invocation"},"populations":[]}"#.to_vec();
/// let wire = ReplayRequestWire {
///     certificate: None,
///     replay_target: RequestTargetWire::function(small, key),
///     invocation: Some(InvocationDocumentRef {
///         authority: "test".to_owned(),
///         identity: "ix://test/invocation".to_owned(),
///         revision_namespace: "test-revisions".to_owned(),
///         revision: "test-revision-1".to_owned(),
///     }),
///     observation: Some(ObservationIdentity {
///         authority: "test".to_owned(),
///         identity: "ix://test/pre".to_owned(),
///     }),
///     source_invocation: Some(InvocationDocumentRef {
///         authority: "test".to_owned(),
///         identity: "ix://test/invocation".to_owned(),
///         revision_namespace: "test-revisions".to_owned(),
///         revision: "test-revision-1".to_owned(),
///     }),
/// #   profile_selections: vec![],
/// #   package: ReplayPackage::read(&site.package, ReplayLimits::default().input_bytes).unwrap(),
/// #   dependencies: Vec::new(),
/// #   source: ReplaySource::Input(vec![CanonicalAssignment {
/// #       parameter: site.site.parameters[0].1.clone(),
/// #       value: WitnessValue::Integer(7),
/// #   }]),
/// #   obligation_identity: fsl_package_base::ObligationIdentity::new(NodeKey::new("fixture", vec![filament_exact::PathSegment::Text("0".to_owned())], 0).unwrap(), None, 0),
/// #   backend: "kani-backend-1".to_owned(),
/// #   state_environment: StateEnvironment::new(vec![]),
/// #   accounting_limits: unlimited,
/// #   stage_limits: std::collections::BTreeMap::new(),
/// #   supplied_limits: None,
/// #   object_environment: None,
/// #   declared_domains: Vec::new(),
/// #   byte_provision: vec![
/// #       ("a".to_owned(), "u".to_owned(), unit.as_bytes().to_vec()),
/// #   ],
/// #   documents: vec![invocation_document, pre_snapshot],
///     // ...every other member names the proved package and its input.
/// };
/// # let mut output_admission = fsl_foundation::budget::OutputAdmission::new(
/// #     fsl_foundation::budget::OutputAdmissionLimits {
/// #         work_units: u64::MAX,
/// #         output_bytes: u64::MAX,
/// #     },
/// # );
/// let replayed = replay(ReplayJob::new(
///     decode(wire, ReplayLimits::default()),
///     &fsl_semantics::model::intake::ModelPackageInput::new(),
///     ReplayLimits::default(),
///     &mut output_admission,
/// ));
/// assert!(replayed.is_ok(), "{replayed:?}");
/// ```
fn replay_observed_temporal(
    request: ReplayRequest,
    compiled: Recompiled,
    caller: CallerLimits,
    cancel: &Cancel,
) -> Result<ReplayResult, ReplayRefusal> {
    let ReplaySource::ObservedTemporal(envelope) = request.source() else {
        return Err(ReplayRefusal::WrongObservedTemporalSource);
    };
    let envelope = envelope.as_ref();
    let Some(target) = request.replay_target() else {
        return Err(ReplayRefusal::WrongModelGraphEntry);
    };
    if target.member() != Ok(TargetMember::StateClause) {
        return Err(ReplayRefusal::WrongObservedTemporalTarget {
            target: Box::new(target.clone()),
        });
    }
    if !matches!(envelope.source(), EnvelopeSource::Witness(_)) {
        return Err(ReplayRefusal::WrongObservedTemporalSource);
    }
    check_envelope_target(&request, envelope.replay_target())?;
    let Some(name) = target.as_state_clause() else {
        return Err(ReplayRefusal::Fault(InternalFault::new(
            "replay.temporal",
            "state-clause-target-has-a-name",
        )));
    };
    if request.obligation_identity() != envelope.obligation_identity() {
        return Err(ReplayRefusal::ObservedTemporalMismatch {
            member: "obligation_identity",
        });
    }
    if request.profile_selections() != envelope.profile_selections() {
        return Err(ReplayRefusal::ObservedTemporalMismatch {
            member: "profile_selections",
        });
    }
    let package_name = compiled.package.clone();
    let package = compiled.checked.package();
    let graph = package.checker_record();
    let Some(clause_node) = graph
        .checked()
        .temporal_clauses()
        .iter()
        .find(|candidate| candidate.clause().name() == name.render_dotted())
    else {
        return Err(ReplayRefusal::UnknownClause {
            clause: name.clone(),
            package: package_name,
        });
    };
    let expected_node = clause_node.identity().clone();
    let expected_occurrence =
        OccurrenceKey::new(expected_node.clone(), clause_node.claim().clone());
    if envelope.clause_node() != &expected_node || envelope.occurrence_key() != &expected_occurrence
    {
        return Err(ReplayRefusal::ObservedTemporalMismatch {
            member: if envelope.clause_node() != &expected_node {
                "clause_node"
            } else {
                "occurrence_key"
            },
        });
    }
    let payload = envelope.family_payload();
    let clause = clause_node.clause();
    if payload.fairness.as_slice() != clause.fairness() {
        return Err(ReplayRefusal::ModelTrace(Box::new(
            fsl_replay_certificate_check::model_check::replay::ModelTraceRefusal::FairnessSet {
                payload: payload.fairness.clone(),
                recompiled: clause.fairness().to_vec(),
            },
        )));
    }
    let packet_position = envelope
        .trace_position()
        .and_then(|position| TemporalPosition::decode(position.as_str()).ok());
    if packet_position != Some(payload.trace_position) {
        return Err(ReplayRefusal::ObservedTemporalInput(LocatedReason::new(
            "/replay/observed_counterexample/trace_position",
            "the envelope and observed payload trace positions differ",
        )));
    }
    if matches!(
        payload.kind,
        fsl_replay_base::model_check::counterexample::ObservedTemporalKind::Formula
    ) {
        let checked_interval = clause.formula().nodes().iter().find_map(|node| match node {
            filament_checked::model::temporal::FormulaNode::Unary { interval, .. }
            | filament_checked::model::temporal::FormulaNode::Binary { interval, .. } => {
                interval.as_ref()
            }
            _ => None,
        });
        let interval_matches = match (checked_interval, payload.interval) {
            (None, None) => true,
            (Some(CheckedInterval::Steps(interval)), Some(packet)) => *interval == packet,
            _ => false,
        };
        if !interval_matches {
            return Err(ReplayRefusal::ObservedTemporalMismatch { member: "interval" });
        }
    }

    let documents: Vec<DocumentRef> = payload
        .prefix
        .iter()
        .map(|step| step.document.clone())
        .collect();
    let len = u64::try_from(documents.len()).unwrap_or(u64::MAX);
    if documents.is_empty() {
        return Err(ReplayRefusal::ObservedTemporalInput(LocatedReason::new(
            "/replay/observed_counterexample/prefix",
            "an observed counterexample must contain at least one document",
        )));
    }
    if payload.trace_position.index() >= len {
        return Err(ReplayRefusal::ObservedTemporalInput(LocatedReason::new(
            "/replay/observed_counterexample/trace_position",
            "trace_position lies outside the represented observed trace",
        )));
    }
    let trace = match payload.loop_start {
        Some(prefix) if prefix < len => TemporalTrace::Lasso {
            prefix,
            loop_len: len - prefix,
        },
        Some(_) => {
            return Err(ReplayRefusal::ObservedTemporalInput(LocatedReason::new(
                "/replay/observed_counterexample/loop",
                "an observed lasso must have a non-empty loop",
            )));
        }
        None => TemporalTrace::Finite { len },
    };
    let evaluator_profile = clause.profile();
    if matches!(trace, TemporalTrace::Lasso { .. })
        && evaluator_profile != filament_checked::model::temporal::TemporalProfile::InfiniteTrace
    {
        return Err(ReplayRefusal::ObservedTemporalRefusal(
            fsl_eval::temporal::TemporalRefusal::LassoUnderBoundedProfile {
                profile: evaluator_profile,
            },
        ));
    }

    let snapshots = request.byte_provision().snapshots();
    let mut environments = Vec::with_capacity(documents.len());
    for document in &documents {
        let (environment, _) = admit_trace_snapshot(
            graph.model_inputs(),
            graph.scope().types(),
            &compiled.packages,
            compiled.model_limits,
            &snapshots,
            document,
            caller.observation,
            &fsl_semantics::source::named_populations(clause_node),
        )
        .map_err(ReplayRefusal::Admission)?;
        environments.push(environment);
    }
    let Some(over) = request.over() else {
        return Err(ReplayRefusal::Input(InputRefusal::ObservationsMismatch));
    };
    let (_, over_type) = clause.over();
    let ValueType::Reference(type_identity) = over_type else {
        return Err(ReplayRefusal::Fault(InternalFault::new(
            "replay.temporal",
            "checked-temporal-over-is-a-reference",
        )));
    };
    let universe = population_universe_for(
        graph.model_inputs(),
        &compiled.packages,
        compiled.model_limits,
        type_identity.clone(),
    )
    .map_err(ReplayRefusal::Admission)?;
    let reference = environments
        .first()
        .and_then(|environment| environment.objects().find(universe, &over.key))
        .ok_or(ReplayRefusal::Input(InputRefusal::ObservationsMismatch))?;
    if let Some(constraint) = clause.fairness().first() {
        return Err(ReplayRefusal::MissingFairnessPremise {
            constraint: constraint.clone(),
        });
    }
    let mut meter = Meter::new(request.accounting_limits()).with_cancel(cancel.clone());
    let evaluation = evaluate_observed(
        package,
        clause_node,
        &environments,
        trace,
        reference,
        &mut meter,
    );
    if evaluation.stopped.is_some() {
        return Err(ReplayRefusal::Fault(InternalFault::new(
            "replay.temporal",
            "observed-holds-evaluation-stopped",
        )));
    }
    let outcome = evaluation
        .result
        .map_err(ReplayRefusal::ObservedTemporalRefusal)?;
    if let Some(cause) = cancel.tripped() {
        return Err(ReplayRefusal::Cancelled(cause));
    }
    Ok(ReplayResult::ObservedTemporal(
        ObservedTemporalResult::settle(
            payload.kind.clone(),
            payload.trace_position,
            outcome,
            // FR-331-AC-9: an observed packet names an undefined atom only.
            evaluation.undefined.and_then(|first| match first.locus {
                fsl_eval::temporal::ObservedLocus::Atom(atom) => Some(
                    filament_checked::model::temporal::FormulaNodeId::from_arena_index(
                        atom.index(),
                    ),
                ),
                fsl_eval::temporal::ObservedLocus::Activation
                | fsl_eval::temporal::ObservedLocus::Capture(_) => None,
            }),
            consumed(&meter),
        ),
    ))
}

/// Which input a [`replay`] evaluates from.
#[derive(Clone, Copy, Debug)]
pub enum ReplayRoute<'a> {
    /// Recompile the admitted request's source (FR-098).
    Source {
        /// Explicit clock configurations for checked temporal clauses.
        temporal_selections: &'a [fsl_package_base::TemporalClockSelection],
    },
    /// Replay a function directly from an admitted checked-v2 package.
    /// Handoff evidence and dependencies are typed inputs outside the request
    /// wire; this route does not compile request source or synthesize a
    /// graph.
    CheckedPackage(fsl_replay_base::model_check::replay::vocabulary::HandoffSupply<'a>),
}

/// The parser calls one source-route replay made, for benchmarks.
#[cfg(feature = "bench-counters")]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ParseCounts {
    /// Source documents parsed at the replay spine boundary.
    pub source: u64,
    /// Package documents parsed.
    pub packages: u64,
}

/// What one [`replay`] reads and spends.
pub struct ReplayJob<'a> {
    /// The edge's route-specific request admission result.
    ///
    /// Replay checks cancellation before surfacing an admission refusal, as it
    /// did when admission ran inside the executor.
    pub request: Result<ReplayRequest, ReplayRequestRefusal>,
    /// The admitted domain packages.
    pub packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    /// Which input the replay evaluates from.
    pub route: ReplayRoute<'a>,
    /// The caller's replay limits.
    pub limits: ReplayLimits,
    /// The caller's original [`Cancel`] handle (ADR-029, FR-277); `None`
    /// leaves the replay uncancelled.
    ///
    /// The handle reaches every supplied-value phase and the call: a
    /// cancellation observed in conversion or admission is
    /// [`ReplayRefusal::Supplied`] with the original cause and its phase
    /// context, one observed during the call [`ReplayRefusal::Cancelled`],
    /// and neither is ever read as a limit.
    pub cancel: Option<&'a Cancel>,
    /// The caller's output admission.
    pub output_owner: &'a mut fsl_foundation::budget::OutputAdmission,
    /// Caller-owned parser counters for the source route, with no
    /// process-global instrumentation.
    #[cfg(feature = "bench-counters")]
    pub parse_counts: Option<&'a mut ParseCounts>,
}

impl<'a> ReplayJob<'a> {
    /// A source-route replay with no clock selections and no cancel handle.
    pub fn new(
        request: Result<ReplayRequest, ReplayRequestRefusal>,
        packages: &'a fsl_semantics::model::intake::ModelPackageInput,
        limits: ReplayLimits,
        output_owner: &'a mut fsl_foundation::budget::OutputAdmission,
    ) -> Self {
        Self {
            request,
            packages,
            route: ReplayRoute::Source {
                temporal_selections: &[],
            },
            limits,
            cancel: None,
            output_owner,
            #[cfg(feature = "bench-counters")]
            parse_counts: None,
        }
    }

    /// Replay with the caller's cancellation handle.
    #[must_use]
    pub fn with_cancel(mut self, cancel: &'a Cancel) -> Self {
        self.cancel = Some(cancel);
        self
    }
}

/// FR-098: replay an admitted request on the job's route. An observed
/// temporal counterexample source dispatches to FR-331 after the common
/// request and package checks.
///
/// The request's `limits.supplied` ceilings bound the conversion helper work
/// H and the final admission helper work A as two cumulative budgets across
/// every argument. A pre-call limit (those two, the per-argument converted
/// nodes against `work_units`, or the occurrence count against
/// `value_occurrences`) makes no call and settles `inconclusive`/`NoValue`
/// carrying [`ReplayResult::pre_call_limit`]: zero replay charges, no
/// `FunctionCall` charge point.
pub fn replay(job: ReplayJob<'_>) -> Result<ReplayResult, ReplayRefusal> {
    let ReplayJob {
        request,
        packages,
        route,
        limits,
        cancel,
        output_owner,
        #[cfg(feature = "bench-counters")]
        parse_counts,
    } = job;
    let uncancelled;
    let cancel = match cancel {
        Some(cancel) => cancel,
        None => {
            uncancelled = Cancel::new();
            &uncancelled
        }
    };
    match route {
        ReplayRoute::Source {
            temporal_selections,
        } => {
            #[cfg(feature = "bench-counters")]
            if let Some(counts) = parse_counts {
                return replay_with_cancel_temporal_selections_and_counter(
                    request,
                    packages,
                    temporal_selections,
                    limits,
                    cancel,
                    &mut CallerParseCounts(counts),
                    output_owner,
                );
            }
            replay_with_cancel_temporal_selections_and_counter(
                request,
                packages,
                temporal_selections,
                limits,
                cancel,
                &mut NoopParseCallCounter,
                output_owner,
            )
        }
        ReplayRoute::CheckedPackage(supply) => {
            replay_from_checked_package(request, packages, supply, limits, cancel, output_owner)
        }
    }
}

#[cfg(feature = "bench-counters")]
struct CallerParseCounts<'a>(&'a mut ParseCounts);

#[cfg(feature = "bench-counters")]
impl ParseCallCounter for CallerParseCounts<'_> {
    fn record_source_parse(&mut self) {
        self.0.source = self.0.source.saturating_add(1);
    }

    fn record_package_parses(&mut self, count: usize) {
        let count = u64::try_from(count).unwrap_or(u64::MAX);
        self.0.packages = self.0.packages.saturating_add(count);
    }
}

/// The checked-package route of [`replay`].
#[allow(clippy::too_many_arguments)]
#[implements(
    "FSpec-FR-197-AC-24",
    "FSpec-FR-197-AC-25",
    "FSpec-FR-197-AC-26",
    "FSpec-FR-197-AC-27",
    "FSpec-FR-197-AC-28",
    "FSpec-FR-197-AC-29",
    "FSpec-FR-323-AC-51",
    "FSpec-FR-336-AC-21"
)]
#[implements("FR-071-AC-7")]
fn replay_from_checked_package(
    request: Result<ReplayRequest, ReplayRequestRefusal>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    supply: fsl_replay_base::model_check::replay::vocabulary::HandoffSupply<'_>,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ReplayResult, ReplayRefusal> {
    if let Some(cause) = cancel.cause() {
        return Err(ReplayRefusal::Cancelled(cause));
    }
    let request = request.map_err(ReplayRefusal::Request)?;
    request.validate_execution(replay_limits, true)?;
    let caller = request_limits(
        request.stage_limits(),
        request.accounting_limits(),
        replay_limits,
    )?;
    let target = request
        .replay_target()
        .ok_or(ReplayRefusal::WrongModelGraphEntry)?;
    let (function_name, owner) = declared_function_target(&request, ReplayEntry::Replay)?;
    if matches!(
        request.source(),
        ReplaySource::Witness(_) | ReplaySource::Input(_)
    ) {
        admit_function_source_observation(&request, caller.observation, cancel, output_owner)?;
    }
    request.check_external_package_bytes(
        supply
            .dependencies
            .iter()
            .map(|artifact| artifact.bytes.len()),
    )?;

    let read_limits = caller.spine.imports;
    let mut budget = read_limits
        .native_join_limits()
        .budget()
        .with_read_storage_limit(u64::MAX);
    let (admitted, dependencies) = fsl_replay_certificate_check::model_check::replay::admit_handoff_package(
        supply,
        request.package().bytes(),
        packages,
        read_limits,
        &mut budget,
    )?;
    let root_identities =
        fsl_package::ReadIdentityRows::read(supply.identities, &admitted, &mut budget)
            .map_err(|refusal| producer_handoff_identities_refusal(refusal, &budget))?;
    let root_equality = supply
        .equality
        .map(|bytes| fsl_package::ReadEqualityRows::read(bytes, &admitted))
        .transpose()
        .map_err(|_| ReplayRefusal::Fault(InternalFault::new("FR-531", "equality-admit")))?;

    let requested_owner = owner.map(LibraryName::as_str);
    let root_selected = requested_owner.is_none_or(|name| name == admitted.name());
    let selected_dependency = if root_selected {
        None
    } else {
        dependencies
            .iter()
            .find(|artifact| Some(artifact.identity.as_str()) == requested_owner)
    };
    let (selected_package, selected_bytes, selected_identities, selected_equality) =
        if root_selected {
            (
                &admitted,
                request.package().bytes(),
                &root_identities,
                root_equality.as_ref(),
            )
        } else if let Some(artifact) = selected_dependency {
            (
                artifact.package.as_ref(),
                artifact.bytes.as_ref(),
                &artifact.identities,
                Some(&artifact.equality),
            )
        } else {
            return Err(ReplayRefusal::UnknownOwner {
                owner: owner.cloned().ok_or_else(|| {
                    ReplayRefusal::Fault(InternalFault::new(
                        "strict-replay",
                        "selected-owner-is-present",
                    ))
                })?,
                package: LibraryName::of_package(&admitted),
            });
        };
    let selected_closure = if root_selected {
        dependencies.clone()
    } else {
        dependencies
            .iter()
            .filter(|artifact| Some(artifact.identity.as_str()) != requested_owner)
            .cloned()
            .collect()
    };
    let bare = fsl_package::BarePackage::new(selected_package)
        .with_canonical_bytes(selected_bytes)
        .with_dependency_artifacts(&selected_closure, &mut budget)
        .map_err(|refusal| producer_handoff_join_refusal(refusal, &budget))?
        .with_supply(
            fsl_package::BareSupply {
                identities: selected_identities,
                equality: selected_equality,
            },
            &mut budget,
        )
        .map_err(|failure| {
            producer_handoff_join_refusal(
                fsl_package_base::DependencyJoinRefusal::from(failure),
                &budget,
            )
        })?;

    let projection = bare
        .project_function(&function_name.render_dotted())
        .map_err(|failure| strict_projection_refusal(failure, &budget, bare.package().name()))?
        .ok_or_else(|| ReplayRefusal::UnknownFunction {
            selection: function_name.clone(),
            package: LibraryName::of_package(bare.package()),
        })?;
    let reader_function = projection.selected_function().ok_or_else(|| {
        ReplayRefusal::Fault(InternalFault::new(
            "strict-replay",
            "projected-function-has-selected-function",
        ))
    })?;
    if owner.is_some_and(|owner| owner.as_str() != bare.package().name()) {
        return Err(ReplayRefusal::UnknownOwner {
            owner: owner
                .cloned()
                .unwrap_or_else(|| LibraryName::of_package(bare.package())),
            package: LibraryName::of_package(&admitted),
        });
    }
    let call_name = fsl_foundation::QualifiedName::unqualified(reader_function.name)
        .map_err(|_| ReplayRefusal::Fault(InternalFault::new("strict-replay", "function-name")))?;
    let call = Selected {
        name: call_name,
        identity: reader_function.node.clone(),
        parameters: reader_function
            .parameters
            .iter()
            .map(|parameter| parameter.node.clone())
            .collect(),
        parameter_names: reader_function
            .parameters
            .iter()
            .map(|parameter| parameter.name.clone())
            .collect(),
        types: reader_function
            .parameters
            .iter()
            .map(|parameter| parameter.value_type.clone())
            .collect(),
    };
    let claim = strict_function_claim(&bare, &projection, &call, target, function_name)?;
    if matches!(claim, FunctionClaim::Predicate)
        && reader_function.result_type != &ValueType::Boolean
    {
        return Err(ReplayRefusal::NotAPredicate {
            selection: function_name.clone(),
            package: LibraryName::of_package(bare.package()),
        });
    }
    let world = bare
        .world()
        .map_err(|failure| strict_projection_refusal(failure, &budget, bare.package().name()))?;
    if request.object_environment().is_some()
        && !object_environment::holds_reference(world.types(), &call.types)
    {
        return Err(ReplayRefusal::UnusedObjectEnvironment);
    }
    let selections = bare.model_selections();
    let model_selection =
        fsl_semantics::model::observation::ModelSelections::from(selections.as_slice());
    let model =
        argument::ReferenceModel::from_selections(model_selection, packages, caller.spine.model);
    let enums = checked_package_enum_declarations(&root_identities, &dependencies);
    let claim_free_plain_call = matches!(request.source(), ReplaySource::ClaimFree)
        && call.parameters.is_empty()
        && matches!(claim, FunctionClaim::Predicate);
    replay_selected_function(
        &request,
        &call,
        &claim,
        claim_free_plain_call,
        world.types(),
        enums,
        &model,
        &bare,
        cancel,
        |references| {
            object_environment::admit_from_projection(
                &request,
                world.types(),
                &model,
                call.identity.clone(),
                references,
                &caller,
            )
        },
        |location| {
            location
                .map(|location| {
                    projection.source_at_location(&bare, location).map_err(|_| {
                        ReplayRefusal::Fault(InternalFault::new(
                            "strict-replay",
                            "function-result-location-has-source-attribution",
                        ))
                    })
                })
                .transpose()
                .map(|region| region.into_iter().flatten().collect())
        },
    )
}

#[implements("FSpec-FR-833-AC-11")]
pub(crate) fn checked_package_enum_declarations(
    root: &fsl_package::ReadIdentityRows,
    dependencies: &[fsl_package::DependencyArtifact],
) -> Vec<argument::EnumDeclaration> {
    let mut declarations = Vec::new();
    for rows in
        std::iter::once(root).chain(dependencies.iter().map(|artifact| &artifact.identities))
    {
        declarations.extend(rows.source_enums().iter().map(|row| {
            argument::EnumDeclaration {
                key: row.declaration.node_key.clone(),
                members: row
                    .members
                    .iter()
                    .map(|member| member.case.to_string())
                    .collect(),
            }
        }));
        declarations.extend(
            rows.model_enum_shapes()
                .iter()
                .map(|row| argument::EnumDeclaration {
                    key: row.node_key.clone(),
                    members: row.cases.iter().map(|case| case.case.to_string()).collect(),
                }),
        );
    }
    declarations
}

fn strict_function_claim(
    package: &fsl_package::BarePackage<'_>,
    projection: &fsl_package::ReaderProtocolProjection,
    call: &Selected,
    target: &ReplayTarget,
    function: &QualifiedName,
) -> Result<FunctionClaim, ReplayRefusal> {
    let key = target
        .occurrence_key()
        .ok_or(ReplayRefusal::WrongModelGraphEntry)?;
    if *key == declaration_occurrence(call.identity.clone()) {
        return Ok(FunctionClaim::Predicate);
    }
    let refused = || ReplayRefusal::ClaimOccurrence {
        key: key.clone(),
        function: function.clone(),
    };
    let requirement = package
        .call_requirements(&function.render_dotted())
        .into_iter()
        .find(|requirement| requirement.occurrence() == key)
        .ok_or_else(refused)?;
    let Some(filament_contract_model::RequirementRecord::ValueValidity(record)) =
        requirement.item().record.as_ref()
    else {
        return Err(refused());
    };
    if package.node_key(&record.owner).as_ref() != Some(&call.identity) {
        return Err(refused());
    }
    let roots = record
        .extent_roots
        .iter()
        .map(|root| {
            package.node_key(root).ok_or_else(|| {
                ReplayRefusal::Fault(InternalFault::new(
                    "strict-replay",
                    "requirement-extent-root-has-structural-key",
                ))
            })
        })
        .collect::<Result<_, _>>()?;
    let site = projection
        .location_for_occurrence(key)
        .cloned()
        .ok_or_else(refused)?;
    Ok(FunctionClaim::Application(ApplicationClaim { site, roots }))
}

fn strict_projection_refusal(
    failure: fsl_package::BareSelectionFailure,
    budget: &filament_contract_model::NativeJoinBudget,
    package: &str,
) -> ReplayRefusal {
    match failure {
        fsl_package::BareSelectionFailure::NativeJoin(failure) => producer_handoff_join_refusal(
            fsl_package_base::DependencyJoinRefusal::from(failure),
            budget,
        ),
        fsl_package::BareSelectionFailure::Identity(_)
        | fsl_package::BareSelectionFailure::Equality(_)
        | fsl_package::BareSelectionFailure::Unsupported(_) => {
            let Ok(view) = failure.into_view(package) else {
                return ReplayRefusal::Fault(InternalFault::new(
                    "strict-replay",
                    "identity-refusal-has-projection-view",
                ));
            };
            ReplayRefusal::PackageEvidence(Box::new(fsl_replay_spine::spine::RunRefusal::PackageProjection(
                view,
            )))
        }
        fsl_package::BareSelectionFailure::FunctionParameterType { position, .. } => {
            ReplayRefusal::PackageEvidence(Box::new(
                fsl_replay_spine::spine::RunRefusal::UnsupportedParameter { position },
            ))
        }
        fsl_package::BareSelectionFailure::FunctionResultType { function, .. } => {
            ReplayRefusal::PackageEvidence(Box::new(
                fsl_replay_spine::spine::RunRefusal::UnsupportedResult {
                    function,
                    reason: fsl_replay_spine::spine::UnsupportedResultReason::PackageResultType,
                },
            ))
        }
        fsl_package::BareSelectionFailure::Slot(failure) => match failure {
            fsl_package::SlotSelectionFailure::Fault(fault) => ReplayRefusal::Fault(fault),
            fsl_package::SlotSelectionFailure::MissingNode(_)
            | fsl_package::SlotSelectionFailure::MalformedNode(_)
            | fsl_package::SlotSelectionFailure::MissingMember { .. } => {
                ReplayRefusal::PackageRead(PackageReadRefusal::Malformed)
            }
        },
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
#[implements("FR-063-AC-7")]
#[implements("FSpec-FR-323-AC-51", "FSpec-FR-207-AC-14")]
#[implements("FR-071-AC-33")]
#[implements("FR-276-AC-1")]
#[implements("FR-071-AC-5", "FR-071-AC-7")]
fn replay_with_cancel_temporal_selections_and_counter<C: ParseCallCounter>(
    request: Result<ReplayRequest, ReplayRequestRefusal>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    temporal_selections: &[fsl_package_base::TemporalClockSelection],
    replay_limits: ReplayLimits,
    cancel: &Cancel,
    parse_calls: &mut C,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ReplayResult, ReplayRefusal> {
    if let Some(cause) = cancel.cause() {
        return Err(ReplayRefusal::Cancelled(cause));
    }
    let request = request.map_err(ReplayRefusal::Request)?;
    request.validate_execution(replay_limits, false)?;
    if matches!(request.source(), ReplaySource::ProtocolAnalysis(_)) {
        return Err(ReplayRefusal::WrongProtocolAnalysisEntry);
    }
    if matches!(request.source(), ReplaySource::ModelGraph(_)) {
        return Err(ReplayRefusal::WrongModelGraphEntry);
    }
    if matches!(request.source(), ReplaySource::ModelTrace) {
        return Err(ReplayRefusal::WrongModelGraphEntry);
    }
    if request
        .replay_target()
        .is_some_and(|target| target.member() == Ok(TargetMember::Function))
    {
        match request.source() {
            ReplaySource::ClaimFree => {
                return Err(ReplayRefusal::Request(
                    ReplayRequestRefusal::ObservationIdentity {
                        pointer: "/replay/observation",
                        cause: fsl_replay_base::request::InvocationIdentityCause::SourceUnavailable,
                    },
                ));
            }
            ReplaySource::Witness(_)
            | ReplaySource::Input(_)
            | ReplaySource::ObservedTemporal(_)
            | ReplaySource::Hybrid(_)
            | ReplaySource::ModelGraph(_)
            | ReplaySource::ModelTrace
            | ReplaySource::ProtocolAnalysis(_) => {}
        }
    }
    let function = match request.source() {
        ReplaySource::ObservedTemporal(_) => None,
        ReplaySource::ModelGraph(_)
        | ReplaySource::ProtocolAnalysis(_)
        | ReplaySource::ModelTrace => None,
        ReplaySource::Witness(_) | ReplaySource::Input(_) | ReplaySource::ClaimFree => {
            Some(declared_function_target(&request, ReplayEntry::Replay)?)
        }
        ReplaySource::Hybrid(_) => None,
    };
    let caller = request_limits(
        request.stage_limits(),
        request.accounting_limits(),
        replay_limits,
    )?;
    if request
        .replay_target()
        .is_some_and(|target| target.member() == Ok(TargetMember::Function))
        && matches!(
            request.source(),
            ReplaySource::Witness(_) | ReplaySource::Input(_)
        )
    {
        admit_function_source_observation(&request, caller.observation, cancel, output_owner)?;
    }
    let compiled = recompile_with_temporal_selections_and_counter::<fsl_package::UseEmissionBudget, _>(
        &request,
        packages,
        &caller,
        temporal_selections,
        parse_calls,
        cancel,
    )?;
    if let ReplaySource::ObservedTemporal(_) = request.source() {
        return replay_observed_temporal(request, compiled, caller, cancel);
    }
    if let ReplaySource::Hybrid(counterexample) = request.source() {
        let counterexample = (**counterexample).clone();
        return replay_hybrid(request, &compiled, &counterexample);
    }
    let (function, owner) = function.ok_or_else(|| {
        ReplayRefusal::Fault(InternalFault::new(
            "replay",
            "non-temporal-source-has-function-target",
        ))
    })?;
    replay_function(&request, &compiled, &caller, function, owner, cancel)
}

/// Resolve and admit the source-selected invocation and its pre snapshot
/// before the function source is recompiled or evaluated.
#[implements(
    "FSpec-FR-197-AC-24",
    "FSpec-FR-197-AC-25",
    "FSpec-FR-197-AC-26",
    "FSpec-FR-197-AC-27",
    "FSpec-FR-197-AC-28",
    "FSpec-FR-197-AC-29",
    "FSpec-FR-336-AC-21"
)]
pub(super) fn admit_function_source_observation(
    request: &ReplayRequest,
    limits: fsl_semantics::model::observation::ObservationLimits,
    cancel: &Cancel,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<(), ReplayRefusal> {
    let invalid = || {
        ReplayRefusal::Request(ReplayRequestRefusal::ObservationIdentity {
            pointer: "/replay/observation",
            cause: fsl_replay_base::request::InvocationIdentityCause::Invalid,
        })
    };
    if !matches!(
        request.source(),
        ReplaySource::Witness(_) | ReplaySource::Input(_)
    ) {
        return Err(ReplayRefusal::Request(
            ReplayRequestRefusal::ObservationIdentity {
                pointer: "/replay/observation",
                cause: fsl_replay_base::request::InvocationIdentityCause::SourceUnavailable,
            },
        ));
    }
    if let Some(cause) = cancel.cause() {
        return Err(ReplayRefusal::Cancelled(cause));
    }
    let selected_invocation = request.source_invocation().ok_or_else(invalid)?;
    let observation = request.observation().ok_or_else(invalid)?;
    output_owner
        .admit_work(1)
        .map_err(ReplayRefusal::OutputAdmission)?;
    let invocation_bytes = resolve_source_document(
        request,
        &selected_invocation.authority,
        &selected_invocation.identity,
        "filament.state.invocation/v1",
        cancel,
        output_owner,
    )?;
    output_owner
        .admit_work(u64::try_from(invocation_bytes.len()).unwrap_or(u64::MAX))
        .map_err(ReplayRefusal::OutputAdmission)?;
    let pre = fsl_semantics::model::observation::function_source_pre_reference(
        &invocation_bytes,
        selected_invocation,
        limits,
    )
    .map_err(source_observation_admission_refusal)?;
    output_owner
        .admit_work(1)
        .map_err(ReplayRefusal::OutputAdmission)?;
    let snapshot_bytes = resolve_source_document(
        request,
        &pre.authority,
        &pre.identity,
        "filament.state.snapshot/v1",
        cancel,
        output_owner,
    )?;
    if let Some(cause) = cancel.cause() {
        return Err(ReplayRefusal::Cancelled(cause));
    }
    output_owner
        .admit_work(u64::try_from(snapshot_bytes.len()).unwrap_or(u64::MAX))
        .map_err(ReplayRefusal::OutputAdmission)?;
    fsl_semantics::model::observation::check_function_source_observation(
        &snapshot_bytes,
        &pre,
        selected_invocation,
        observation,
        limits,
    )
    .map_err(source_observation_admission_refusal)
}

fn source_observation_admission_refusal(failure: AdmissionFailure) -> ReplayRefusal {
    let invalid_input = match &failure {
        AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) => {
            Code::from_code(record.catalog.code()) == Some(Code::InvalidRuntimeInput)
                && record.catalog.cause() == "invalid-value"
        }
        AdmissionFailure::Fault(_) => false,
    };
    if invalid_input {
        observation_invalid_refusal()
    } else {
        ReplayRefusal::Admission(failure)
    }
}

/// Select the unique byte content for one source document identity across
/// ordinary source provisions and the request's document provisions.
#[implements("FR-071-AC-33")]
fn resolve_source_document(
    request: &ReplayRequest,
    authority: &str,
    identity: &str,
    expected_format: &str,
    cancel: &Cancel,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Vec<u8>, ReplayRefusal> {
    let mut selected: Option<&[u8]> = None;
    for (provided_authority, provided_identity, bytes) in request.byte_provision().entries() {
        if provided_authority == authority && provided_identity == identity {
            if let Some(cause) = cancel.cause() {
                return Err(ReplayRefusal::Cancelled(cause));
            }
            output_owner
                .admit_work(u64::try_from(bytes.len()).unwrap_or(u64::MAX))
                .map_err(ReplayRefusal::OutputAdmission)?;
            if fsl_semantics::model::observation::document_format(bytes) == Some(expected_format) {
                select_source_bytes(&mut selected, bytes)?;
            }
        }
    }
    for bytes in request.byte_provision().documents() {
        if let Some(cause) = cancel.cause() {
            return Err(ReplayRefusal::Cancelled(cause));
        }
        output_owner
            .admit_work(u64::try_from(bytes.len()).unwrap_or(u64::MAX))
            .map_err(ReplayRefusal::OutputAdmission)?;
        if fsl_semantics::model::observation::document_format(bytes) != Some(expected_format) {
            continue;
        }
        let Some(reference) = fsl_semantics::model::observation::document_reference(bytes) else {
            continue;
        };
        if reference.authority == authority && reference.identity == identity {
            select_source_bytes(&mut selected, bytes)?;
        }
    }
    selected
        .map(<[u8]>::to_vec)
        .ok_or_else(source_observation_unavailable_refusal)
}

#[implements("FR-071-AC-33")]
fn source_observation_unavailable_refusal() -> ReplayRefusal {
    ReplayRefusal::Request(ReplayRequestRefusal::ObservationIdentity {
        pointer: "/replay/observation",
        cause: fsl_replay_base::request::InvocationIdentityCause::SourceUnavailable,
    })
}

fn observation_invalid_refusal() -> ReplayRefusal {
    ReplayRefusal::Request(ReplayRequestRefusal::ObservationIdentity {
        pointer: "/replay/observation",
        cause: fsl_replay_base::request::InvocationIdentityCause::Invalid,
    })
}

fn select_source_bytes<'a>(
    selected: &mut Option<&'a [u8]>,
    candidate: &'a [u8],
) -> Result<(), ReplayRefusal> {
    if selected.is_some_and(|existing| existing != candidate) {
        return Err(ReplayRefusal::Request(
            ReplayRequestRefusal::IdentityContentConflict,
        ));
    }
    *selected = Some(candidate);
    Ok(())
}

/// Evaluate and settle an already recompiled function claim under its caller's limits.
#[deny(clippy::wildcard_enum_match_arm)]
#[implements("FR-063-AC-7", "FR-098-AC-18", "FR-098-AC-22", "FR-098-AC-27")]
fn replay_function(
    request: &ReplayRequest,
    compiled: &Recompiled,
    caller: &CallerLimits,
    function: &QualifiedName,
    owner: Option<&LibraryName>,
    cancel: &Cancel,
) -> Result<ReplayResult, ReplayRefusal> {
    // FR-098, FR-121: the function is looked up in the owner's package when
    // the target names one, and in the unit's own only otherwise.
    let declaring = compiled.declaring(owner)?;
    let package = declaring.package;
    let replay_target = request
        .replay_target()
        .ok_or(ReplayRefusal::WrongModelGraphEntry)?;
    let claim = function_claim(declaring, function, replay_target)?;
    let call = select(declaring, function, claim.kind())?;
    // Claim-free settlement requires its explicit source marker. Even an
    // empty Input remains a stored counterexample and keeps violation claim.
    let claim_free_plain_call = matches!(request.source(), ReplaySource::ClaimFree)
        && call.parameters.is_empty()
        && matches!(&claim, FunctionClaim::Predicate);
    // FR-098 step 1, after the join and before any conversion.
    if request.object_environment().is_some()
        && !object_environment::holds_reference(package.checked().scope().types(), &call.types)
    {
        return Err(ReplayRefusal::UnusedObjectEnvironment);
    }
    let model = argument::reference_model(&compiled, package);
    replay_selected_function(
        request,
        &call,
        &claim,
        claim_free_plain_call,
        package.checked().scope().types(),
        argument::enum_declarations(package),
        &model,
        package,
        cancel,
        |references| {
            object_environment::admit(
                request,
                compiled,
                declaring,
                call.identity.clone(),
                references,
                caller,
            )
        },
        |location| {
            Ok(location
                .and_then(|location| package.checker_record().region(location))
                .into_iter()
                .collect())
        },
    )
}

/// Run and settle a selected function over either the source checked package
/// or the strict checked-v2 package projection. Argument joining, conversion,
/// cancellation, supplied-value accounting, call evaluation and claim
/// settlement have one definition across both admissions.
#[allow(clippy::too_many_arguments)]
#[deny(clippy::wildcard_enum_match_arm)]
#[implements("FR-063-AC-7")]
fn replay_selected_function<P, E, R>(
    request: &ReplayRequest,
    call: &Selected,
    claim: &FunctionClaim,
    claim_free_plain_call: bool,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    enums: Vec<argument::EnumDeclaration>,
    model: &argument::ReferenceModel<'_>,
    package: &P,
    cancel: &Cancel,
    admit_environment: E,
    regions: R,
) -> Result<ReplayResult, ReplayRefusal>
where
    P: CheckedPackageEvaluation,
    E: FnOnce(
        &[(usize, filament_exact::ObjectReference)],
    ) -> Result<ObjectEnvironment, ReplayRefusal>,
    R: FnOnce(
        Option<&Location>,
    ) -> Result<Vec<fsl_foundation::source::provenance::SourceRegion>, ReplayRefusal>,
{
    let joined = arguments_for_parameters(
        &call.parameters,
        &call.types,
        request.source(),
        request.obligation_identity(),
        claim.unread_roots(),
    )?;
    let limits = request.accounting_limits();
    let mut run = SuppliedRun::new(request.supplied_limits(), cancel.clone())
        .map_err(ReplayRefusal::Supplied)?;
    let converted = match argument::convert_arguments_from_projection(
        types,
        enums,
        &call.types,
        &joined,
        &limits,
        &mut run,
        model,
    ) {
        Ok(converted) => converted,
        Err(Stopped::Refusal(refusal)) => return Err(*refusal),
        Err(Stopped::Supplied(failure)) => return settle_supplied(request, failure),
    };
    // FR-098 steps 3 and 4: without a named environment the call runs over
    // unresolved references; otherwise the selected package route admits the
    // request's actual environment and resolves every converted reference.
    let environment = if request.object_environment().is_some() {
        admit_environment(&converted.references)?
    } else {
        ObjectEnvironment::default().with_unresolved_references()
    };
    let mut meter = Meter::new(limits).with_cancel(cancel.clone());
    let evaluation = match package.call_supplied(
        &call.name,
        converted.values,
        &environment,
        &mut meter,
        &mut run,
    ) {
        Ok(evaluation) => evaluation,
        // A supplied-phase stop is the run's full record, whatever arm the
        // checked call gave it; anything else is the call's own failure.
        Err(failure) => return after_call_failure(request, &run, failure),
    };
    if let Some(cause) = cancel.tripped() {
        return Err(ReplayRefusal::Cancelled(cause));
    }
    let mut limit = None;
    // FR-098 "Application claim: the observation": the call stopped
    // undefined at the application step of the claim's own site. A stop
    // inside an operand or at another occurrence is no observation. The
    // evaluation's frame depth distinguishes a stop at the same source site
    // in a nested call from the selected call's own stop.
    let failed_at_site = match &claim {
        FunctionClaim::Application(application) => {
            evaluation.frame_depth == 0 && evaluation.location.as_ref() == Some(&application.site)
        }
        FunctionClaim::Predicate => false,
    };
    let (replayed, value) = match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => match (&claim, value) {
            (FunctionClaim::Predicate, Value::Boolean(holds)) => (
                if holds {
                    Category::Success
                } else {
                    Category::Violation
                },
                Some(EvaluatedValue::Boolean(holds)),
            ),
            // A completed call with no failing observation holds the claim,
            // whether or not it evaluated the occurrence on any path. FR-098's
            // "completes outside the record's result bound" arm is not
            // implemented: no checked package reaches it, and omitting it
            // fails safe (a missed reproduction, never an invented one).
            (FunctionClaim::Application(_), _) => {
                (Category::Success, Some(EvaluatedValue::Boolean(true)))
            }
            // `select` admitted only a function declared `Boolean`.
            (FunctionClaim::Predicate, _) => {
                return Err(ReplayRefusal::Fault(InternalFault::new(
                    "replay",
                    "boolean-function-completes-a-boolean",
                )));
            }
        },
        FamilyOutcome::Evaluated(Outcome::Undefined(_)) if failed_at_site => {
            (Category::Violation, Some(EvaluatedValue::Boolean(false)))
        }
        FamilyOutcome::Evaluated(Outcome::Refused(_)) => (Category::Refusal, None),
        FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)) => {
            limit = Some(incomplete);
            (Category::Incomplete, None)
        }
        // O-16's `undefined` row is not a proof category, and a
        // family-owned result is not a kernel verdict: neither agrees.
        FamilyOutcome::Evaluated(Outcome::Undefined(_)) | FamilyOutcome::FamilyEvaluated(_) => {
            (Category::Inconclusive, None)
        }
        // FR-063: no arm for the probe variant under `--cfg seam_probe`
        // alone -- this match is the replay facade's own seam over
        // `FamilyOutcome` (`E0004` in `xtask seam-probe`'s build of this
        // crate): a family whose S6a result is new widens the facade here
        // (ADR-013 TK-01). The arm below exists only in the probe's build of
        // the root crate (`--cfg seam_probe_replay_downstream`), which
        // depends on this crate. Do not add a catch-all to make it compile.
        #[cfg(seam_probe_replay_downstream)]
        FamilyOutcome::__SeamProbe => {
            unreachable!("never constructed outside the probe build")
        }
    };
    let regions = regions(evaluation.location.as_ref())?;
    let settled = settle(
        request,
        replayed,
        value,
        regions,
        consumed(&meter),
        claim_free_plain_call,
    )
    .with_function_parameter_paths(function_parameter_paths(request, &call.parameter_names));
    Ok(match limit {
        Some(incomplete) => settled.with_limit(incomplete),
        None => settled,
    })
}

/// FR-098's hybrid `state_clause` arm: resolve the claim in the recompiled
/// graph, admit the caller's trace, then run FR-193 static and exact replay.
fn replay_hybrid(
    request: ReplayRequest,
    compiled: &Recompiled,
    counterexample: &HybridCounterexample,
) -> Result<ReplayResult, ReplayRefusal> {
    let target = request
        .replay_target()
        .ok_or(ReplayRefusal::WrongModelGraphEntry)?;
    let Some(clause) = target.as_state_clause() else {
        return Err(wrong_target(
            target,
            ReplayEntry::ReplayStateClause,
            TargetMember::StateClause,
        ));
    };
    let graph = compiled.checked.package().checker_record();
    let claim_position = match clause.segments() {
        [name] => graph
            .hybrid_claim_sites()
            .iter()
            .position(|site| site.name == name.as_str()),
        _ => None,
    }
    .ok_or_else(|| ReplayRefusal::UnknownClause {
        clause: clause.clone(),
        package: compiled.package.clone(),
    })?;
    let claim = graph
        .hybrid_claims()
        .get(claim_position)
        .ok_or_else(|| ReplayRefusal::Fault(InternalFault::new("replay", "hybrid-claim-model")))?;
    let model = graph
        .hybrid_models()
        .get(claim.model.get())
        .ok_or_else(|| ReplayRefusal::Fault(InternalFault::new("replay", "hybrid-claim-model")))?;
    fsl_replay_certificate_check::hybrid_replay::admit(model, &counterexample.trace)
        .map_err(ReplayRefusal::HybridTrace)?;
    let certificate = request
        .hybrid_certificate()
        .map(|value| {
            fsl_replay_certificate_check::hybrid_replay::read_certificate(
                model,
                fsl_replay_certificate_check::hybrid_replay::Expect::Witness(&counterexample.trace),
                value,
            )
        })
        .transpose()
        .map_err(|refusal| ReplayRefusal::HybridCertificate(refusal.under("/replay")))?;

    let work_units = request.accounting_limits().work_units;
    let mut meter = HybridReplayMeter::new(work_units);
    let static_outcome = match static_replay(graph, claim, &counterexample.trace, &mut meter) {
        Ok(outcome) => outcome,
        Err(HybridReplayRefusal::ResourceExhausted { .. }) => {
            return Ok(ReplayResult::Hybrid(fsl_replay_base::result::hybrid_result(HybridReplaySettlement::Incomplete { work_units }, None)));
        }
        Err(refusal) => return Err(hybrid_runtime_refusal(refusal)),
    };
    let exact = match exact_replay(graph, claim, &counterexample.trace, &mut meter) {
        Ok(exact) => exact,
        Err(HybridReplayRefusal::ResourceExhausted { .. }) => {
            return Ok(ReplayResult::Hybrid(fsl_replay_base::result::hybrid_result(HybridReplaySettlement::Incomplete { work_units }, None)));
        }
        Err(refusal) => return Err(hybrid_runtime_refusal(refusal)),
    };
    let (settlement, counterexample_wire) = match exact {
        ExactReplay::Reproduced(found) => {
            let wire = hybrid_counterexample_wire(compiled, graph, claim_position, model, &found)?;
            (
                HybridReplaySettlement::Reproduced {
                    replay: HybridReplayRecord {
                        static_outcome,
                        exact_reproduced: true,
                    },
                    counterexample: found,
                },
                Some(wire),
            )
        }
        ExactReplay::NotReproduced { at, check } => (
            HybridReplaySettlement::Inconclusive {
                replay: ReplayRecord {
                    static_outcome,
                    exact: Some(ExactRecord::NotReproduced { at, check }),
                },
                disagreement: fsl_replay_base::result::HybridTraceDisagreement::NotReproduced {
                    counterexample: Box::new(counterexample.clone()),
                },
            },
            Some(hybrid_counterexample_wire(
                compiled,
                graph,
                claim_position,
                model,
                counterexample,
            )?),
        ),
        ExactReplay::NotExact => {
            let witnessed = match &certificate {
                Some(certificate) => fsl_replay_certificate_check::hybrid_replay::check_certificate(
                    graph,
                    claim,
                    certificate,
                    None,
                    Some(&counterexample.trace),
                    &mut meter,
                )
                .map_err(hybrid_runtime_refusal)?,
                None => fsl_replay_certificate_check::hybrid_replay::CertificateOutcome::Rejected(
                    fsl_replay_certificate_check::hybrid_replay::Rejection {
                        rule: fsl_replay_certificate_check::hybrid_replay::HybridCertificateRule::WitnessStart,
                        at: String::new(),
                    },
                ),
            };
            let record = ReplayRecord {
                static_outcome,
                exact: Some(ExactRecord::NotExact),
            };
            match witnessed {
                fsl_replay_certificate_check::hybrid_replay::CertificateOutcome::Accepted(
                    fsl_replay_certificate_check::hybrid_replay::Acceptance::Witness(decisive),
                ) if fsl_replay_certificate_check::hybrid::witness_agrees(&counterexample.kind, &decisive) => {
                    let found = HybridCounterexample {
                        kind: decisive.kind,
                        trace: counterexample.trace.clone(),
                    };
                    let wire =
                        hybrid_counterexample_wire(compiled, graph, claim_position, model, &found)?;
                    (
                        HybridReplaySettlement::ReproducedWithValidatedWitness { replay: record },
                        Some(wire),
                    )
                }
                fsl_replay_certificate_check::hybrid_replay::CertificateOutcome::Rejected(rejection)
                    if certificate.is_some()
                        && rejection.rule
                            == fsl_replay_certificate_check::hybrid_replay::HybridCertificateRule::WorkLimit =>
                {
                    (HybridReplaySettlement::Incomplete { work_units }, None)
                }
                _ => (
                    HybridReplaySettlement::Inconclusive {
                        replay: record,
                        disagreement: fsl_replay_base::result::HybridTraceDisagreement::NotExact {
                            counterexample: Box::new(counterexample.clone()),
                        },
                    },
                    Some(hybrid_counterexample_wire(
                        compiled,
                        graph,
                        claim_position,
                        model,
                        counterexample,
                    )?),
                ),
            }
        }
    };
    Ok(ReplayResult::Hybrid(fsl_replay_base::result::hybrid_result(settlement, counterexample_wire)))
}

fn hybrid_counterexample_wire(
    compiled: &Recompiled,
    graph: &fsl_semantics::check::SourceCheckedGraph,
    claim: usize,
    model: &fsl_semantics::check::CheckedHybridModel,
    counterexample: &HybridCounterexample,
) -> Result<serde_json::Value, ReplayRefusal> {
    let locus = match &counterexample.kind {
        HybridCounterexampleKind::Formula => None,
        HybridCounterexampleKind::UndefinedEvaluation { at, .. } => {
            let wire = fsl_package_base::wire_id::WireGraph::read_package_bytes(
                compiled.emitted.package().bytes(),
            )
            .map_err(|_| {
                ReplayRefusal::Fault(InternalFault::new(
                    "replay",
                    "hybrid-counterexample-wire-graph",
                ))
            })?;
            Some(
                fsl_replay_certificate_check::hybrid::hybrid_locus_wire(graph, &wire, claim, &at.locus).ok_or_else(|| {
                    ReplayRefusal::Fault(InternalFault::new(
                        "replay",
                        "hybrid-counterexample-locus-is-spellable",
                    ))
                })?,
            )
        }
    };
    Ok(counterexample.to_wire(model, &|_| locus.clone().unwrap_or(serde_json::Value::Null)))
}

/// FR-750's hybrid replay refusal mapping for checked-package faults.
fn hybrid_runtime_refusal(refusal: HybridReplayRefusal) -> ReplayRefusal {
    match refusal {
        HybridReplayRefusal::Trace(trace) => ReplayRefusal::HybridTrace(trace),
        HybridReplayRefusal::UnknownModel(_) => {
            ReplayRefusal::Fault(InternalFault::new("replay", "hybrid-claim-model"))
        }
        HybridReplayRefusal::Expansion(_) => {
            ReplayRefusal::Fault(InternalFault::new("replay", "hybrid-call-expansion"))
        }
        HybridReplayRefusal::Exact(ExactGap::IllKindedTerm) => {
            ReplayRefusal::Fault(InternalFault::new("replay", "hybrid-term-kind"))
        }
        HybridReplayRefusal::Exact(_) => {
            ReplayRefusal::Fault(InternalFault::new("replay", "hybrid-exact-replay"))
        }
        HybridReplayRefusal::ResourceExhausted { .. } => ReplayRefusal::Fault(InternalFault::new(
            "replay",
            "hybrid-resource-exhaustion-settles-incomplete",
        )),
        HybridReplayRefusal::CertificateRetention { rejection, failure } => {
            ReplayRefusal::CertificateRetention { rejection, failure }
        }
    }
}

/// The checked call's failure, read as the run's full supplied-phase record
/// when the run stopped (FR-277), and as the call's own failure otherwise.
fn after_call_failure(
    request: &ReplayRequest,
    run: &SuppliedRun,
    failure: CallFailure,
) -> Result<ReplayResult, ReplayRefusal> {
    match run.failure() {
        Some(recorded) => settle_supplied(request, recorded.clone()),
        None => Err(call_failure_to_replay_refusal(failure)),
    }
}

/// A supplied-value phase that stopped before the call: a helper or counter
/// ceiling settles the replay `inconclusive`/`NoValue` with the phase-marked
/// pre-call limit; every other stop is its own typed refusal (FR-277).
fn settle_supplied(
    request: &ReplayRequest,
    failure: SuppliedFailure,
) -> Result<ReplayResult, ReplayRefusal> {
    match failure {
        SuppliedFailure::Stop(stop) if stop.limit().is_some() => Ok(settle(
            request,
            Category::Incomplete,
            None,
            Vec::new(),
            charges(std::iter::empty()),
            false,
        )
        .with_pre_call(stop)),
        SuppliedFailure::Stop(stop) => Err(ReplayRefusal::Supplied(stop)),
        SuppliedFailure::Unsupported(stop) => Err(ReplayRefusal::UnsupportedHelper(stop)),
        SuppliedFailure::Fault(fault) => Err(ReplayRefusal::Fault(fault)),
    }
}

/// The result on the arm of the request's replay source.
fn settle(
    request: &ReplayRequest,
    replayed: Category,
    value: Option<EvaluatedValue>,
    regions: Vec<fsl_foundation::source::provenance::SourceRegion>,
    charges: ScalarLimits,
    claim_free_plain_call: bool,
) -> ReplayResult {
    let proved = ReplayResultVerdict::from_category(if claim_free_plain_call {
        replayed
    } else {
        Category::Violation
    });
    // ADR-031 SW-7: a function call's result has no decisive occurrence, so
    // it carries no record.
    match request.source() {
        ReplaySource::Witness(_) => ReplayResult::Witness(WitnessArmResult::settle(
            proved,
            ReplayResultVerdict::from_category(replayed),
            replayed,
            value,
            WitnessCheck::Agrees(None),
            regions,
            charges,
        )),
        ReplaySource::Input(_) | ReplaySource::ClaimFree => {
            ReplayResult::Input(InputArmResult::settle(
                proved,
                ReplayResultVerdict::from_category(replayed),
                replayed,
                value,
                WitnessCheck::Agrees(None),
                regions,
                charges,
            ))
        }
        ReplaySource::ObservedTemporal(_) => {
            unreachable!("observed temporal requests dispatch before function replay settlement")
        }
        ReplaySource::ModelGraph(_) => {
            unreachable!("state-graph requests dispatch before function replay settlement")
        }
        ReplaySource::ProtocolAnalysis(_) => {
            unreachable!("protocol analysis requests dispatch before function replay settlement")
        }
        ReplaySource::ModelTrace => {
            unreachable!("model-trace requests dispatch through the typed model entry")
        }
        ReplaySource::Hybrid(_) => {
            unreachable!("hybrid requests dispatch before function replay settlement")
        }
    }
}

/// FR-096-AC-15, SR-746 FND-002: a broken S6a invariant -- including a
/// kernel `Refusal::CheckedInvariant`, which the seam itself now turns into
/// `CallFailure::Fault` before `package.call` ever returns -- settles
/// `Err(ReplayRefusal::Fault(_))`, never `Ok(ReplayResult::..)` with
/// `Category::Refusal`. `CallFailure::Input` passes its own refusal
/// through unchanged.
fn call_failure_to_replay_refusal(failure: CallFailure) -> ReplayRefusal {
    match failure {
        CallFailure::Input(refusal) => ReplayRefusal::Input(refusal),
        // FR-049-AC-2: the call's entry refused its object environment, a
        // caller input refusal. This path selects no checked protocol slot,
        // so every other admission failure is a broken invariant.
        CallFailure::Admission(failure) => {
            match fsl_eval::value::object_environment_refusal(&failure) {
                Some(record) => {
                    ReplayRefusal::ObjectEnvironment(ObjectEnvironmentFailure::Admission(
                        fsl_semantics::model::observation::AdmissionFailure::Refused(Box::new(
                            record.clone(),
                        )),
                    ))
                }
                None => ReplayRefusal::Fault(InternalFault::new(
                    "call",
                    "function-replay-has-no-protocol-slot-admission",
                )),
            }
        }
        CallFailure::Fault(fault) => ReplayRefusal::Fault(fault),
        // The request replay path constructs no registered host body. Body
        // failures are surfaced unchanged by the checked application facade.
        CallFailure::Body(_) => unreachable!("request replay registers no host bodies"),
        CallFailure::Storage { parameter, failure } => ReplayRefusal::Storage {
            position: parameter,
            failure,
        },
        CallFailure::Supplied(stop) => ReplayRefusal::Supplied(stop),
        CallFailure::UnsupportedHelper(stop) => ReplayRefusal::UnsupportedHelper(stop),
        CallFailure::Cancelled(cause) => ReplayRefusal::Cancelled(cause),
        // Only a prepared entry on another backend or a prepare limit
        // returns these, and the checked interpreter returns neither.
        CallFailure::Unsupported(_) | CallFailure::Limit(_) => ReplayRefusal::Fault(
            InternalFault::new("call", "interpreter-returns-no-prepare-refusal"),
        ),
    }
}

/// What a replay claims of the function it selects.
#[derive(Clone, Copy)]
enum Claim {
    /// A Boolean predicate is false at the bindings ([`replay`]).
    Predicate,
    /// An application of the function's body is undefined at the bindings
    /// ([`replay`]); the function may declare any result type.
    Application,
    /// The generated code's outcome equals FSL's `f(b)`
    /// ([`replay_value_parity`]).
    ValueParity,
}

/// The claim a `function` request's `occurrence_key` selects (FR-098 "The
/// claim a function request decides").
enum FunctionClaim {
    /// The function's `declaration` occurrence: the function returns `true`.
    Predicate,
    /// A `value-validity` record the function owns: the application at the
    /// record's occurrence is defined and within the record's result bound.
    Application(ApplicationClaim),
}

/// An application claim: where its application is evaluated and which of
/// the function's parameters its extent reads.
struct ApplicationClaim {
    /// The record's claim site, the `Location` `check` paired with its key.
    site: Location,
    /// The extent roots that are parameter nodes of the function.
    roots: BTreeSet<NodeKey>,
}

impl FunctionClaim {
    /// The claim as `select` reads it.
    fn kind(&self) -> Claim {
        match self {
            Self::Predicate => Claim::Predicate,
            Self::Application(_) => Claim::Application,
        }
    }

    /// The extent roots an application claim's replay source must bind; an
    /// owner parameter outside them may be left unbound (FR-098 "unread
    /// parameters"). `None` for a predicate claim, which binds every
    /// parameter.
    fn unread_roots(&self) -> Option<&BTreeSet<NodeKey>> {
        match self {
            Self::Predicate => None,
            Self::Application(application) => Some(&application.roots),
        }
    }
}

/// Resolve the claim `target`'s occurrence key selects for the function
/// `name`, after the function resolves and before the argument join: the
/// predicate claim at the function's `declaration` occurrence, else the
/// application claim of a `value-validity` record the function owns, else
/// [`ReplayRefusal::ClaimOccurrence`].
fn function_claim(
    declaring: Declaring<'_>,
    name: &QualifiedName,
    target: &ReplayTarget,
) -> Result<FunctionClaim, ReplayRefusal> {
    let (segment, callable) = lookup(declaring, name)?;
    let fault = |invariant| ReplayRefusal::Fault(InternalFault::new("replay", invariant));
    let key = target
        .occurrence_key()
        .ok_or_else(|| fault("function-request-carries-an-occurrence-key"))?;
    if *key == declaration_occurrence(callable.identity().clone()) {
        return Ok(FunctionClaim::Predicate);
    }
    let graph = declaring.package.checker_record();
    let refused = || ReplayRefusal::ClaimOccurrence {
        key: key.clone(),
        function: name.clone(),
    };
    let record = graph
        .requirements()
        .get(key)
        .filter(|record| {
            record.requirements().kind() == Capability::ValueValidity
                && record.owner() == Some(segment.as_str())
        })
        .ok_or_else(refused)?;
    let semantic = graph.semantic_graph();
    let node = semantic
        .node(key.node().clone())
        .map(|node| node.key().clone())
        .ok_or_else(refused)?;
    let site = graph
        .checked()
        .occurrences()
        .resolve(&node, key.origin())
        .cloned()
        .ok_or_else(|| fault("requirement-record-has-a-claim-site"))?;
    let roots = record
        .extent_roots()
        .iter()
        .map(|root| {
            semantic
                .node(root.clone())
                .map(|node| node.key().clone())
                .ok_or_else(|| fault("extent-root-is-a-node"))
        })
        .collect::<Result<_, _>>()?;
    Ok(FunctionClaim::Application(ApplicationClaim { site, roots }))
}

/// The selected function: its S6a name, and its parameter nodes and
/// declared types in declared order.
struct Selected {
    name: fsl_foundation::QualifiedName,
    /// The function's node.
    identity: NodeKey,
    parameters: Vec<NodeKey>,
    /// The parameter names corresponding to `parameters`, in declaration
    /// order, for FR-207 invocation-rooted value paths.
    parameter_names: Vec<String>,
    types: Vec<ValueType>,
}

/// The function `name` selects in the recompiled package, by name lookup in
/// its declarations (OQ-5): its one segment and its callable. A name that
/// resolves to none refuses [`ReplayRefusal::UnknownFunction`].
/// FSpec FR-323 resolution, first step: the request's `function` replay
/// target, or the `unknown-member` refusal of `entry` for any other target
/// (FR-098, FR-357, FR-358), made after the request decodes and before it
/// recompiles.
pub(crate) fn function_target(
    request: &ReplayRequest,
    entry: ReplayEntry,
) -> Result<&QualifiedName, ReplayRefusal> {
    let (name, owner) = declared_function_target(request, entry)?;
    match (owner, request.replay_target()) {
        (Some(_), Some(target)) => Err(ReplayRefusal::ImportedFunctionTarget {
            target: Box::new(target.clone()),
            entry,
        }),
        (Some(_), None) | (None, _) => Ok(name),
    }
}

/// The `function` target's name and its declaring owner, if it names one.
pub(crate) fn declared_function_target(
    request: &ReplayRequest,
    entry: ReplayEntry,
) -> Result<(&QualifiedName, Option<&LibraryName>), ReplayRefusal> {
    let target = request
        .replay_target()
        .ok_or(ReplayRefusal::WrongModelGraphEntry)?;
    target
        .as_function()
        .map(|name| (name, target.function_owner()))
        .ok_or_else(|| wrong_target(target, entry, TargetMember::Function))
}

/// `entry` reads `member`, but the request's target is `target`.
#[doc(hidden)]
pub fn wrong_target(
    target: &ReplayTarget,
    entry: ReplayEntry,
    member: TargetMember,
) -> ReplayRefusal {
    ReplayRefusal::WrongReplayTarget {
        target: Box::new(target.clone()),
        entry,
        member,
    }
}

/// FR-116, FR-122 check 2: the envelope's replay target is the request's.
#[doc(hidden)]
pub fn check_envelope_target(
    request: &ReplayRequest,
    envelope: &ReplayTarget,
) -> Result<(), ReplayRefusal> {
    let Some(target) = request.replay_target() else {
        return Err(ReplayRefusal::WrongModelGraphEntry);
    };
    if target == envelope {
        return Ok(());
    }
    Err(ReplayRefusal::TargetMismatch {
        request: Box::new(target.clone()),
        envelope: Box::new(envelope.clone()),
    })
}

pub(crate) fn lookup<'a>(
    declaring: Declaring<'a>,
    name: &'a QualifiedName,
) -> Result<
    (
        &'a Identifier,
        filament_checked::model::function::CallableFunction<'a>,
    ),
    ReplayRefusal,
> {
    let unknown = || ReplayRefusal::UnknownFunction {
        selection: name.clone(),
        package: declaring.library.clone(),
    };
    let [segment] = name.segments() else {
        return Err(unknown());
    };
    let callable = declaring
        .package
        .checked()
        .functions()
        .callable(segment.as_str())
        .ok_or_else(unknown)?;
    // A function of another package is callable only through an import, which
    // ADR-015 D-5 allows when its signature is package-independent.
    if declaring.imported && !callable.is_importable() {
        return Err(ReplayRefusal::NotImportable {
            selection: name.clone(),
            package: declaring.library.clone(),
        });
    }
    Ok((segment, callable))
}

/// OQ-5: resolve `name` by name lookup in the recompiled package's
/// declarations -- the one name lookup after the check stage (R-06).
/// Complete-V1 declares no qualified names, so only a one-segment name
/// can resolve. A predicate replay of a function whose declared result is
/// not `Boolean` states no property, and a value-parity replay of one whose
/// result is `Boolean` is a predicate's; each refuses here, before any call
/// or charge.
fn select(
    declaring: Declaring<'_>,
    name: &QualifiedName,
    claim: Claim,
) -> Result<Selected, ReplayRefusal> {
    let package = declaring.package;
    let (segment, callable) = lookup(declaring, name)?;
    match (claim, *callable.result() == ValueType::Boolean) {
        (Claim::Predicate, true) | (Claim::ValueParity, false) | (Claim::Application, _) => {}
        (Claim::Predicate, false) => {
            return Err(ReplayRefusal::NotAPredicate {
                selection: name.clone(),
                package: declaring.library.clone(),
            });
        }
        (Claim::ValueParity, true) => {
            return Err(ReplayRefusal::NotAValueFunction {
                selection: name.clone(),
                package: declaring.library.clone(),
            });
        }
    }
    let types: Vec<ValueType> = callable
        .parameters()
        .iter()
        .map(|(_, value_type)| value_type.clone())
        .collect();
    let parameter_names = callable
        .parameters()
        .iter()
        .map(|(name, _)| name.clone())
        .collect();
    let parameters = callable_parameter_keys(package, &callable).map_err(ReplayRefusal::Fault)?;
    let name = fsl_foundation::QualifiedName::unqualified(segment.as_str()).map_err(|_| {
        ReplayRefusal::UnknownFunction {
            selection: name.clone(),
            package: declaring.library.clone(),
        }
    })?;
    Ok(Selected {
        name,
        identity: callable.identity().clone(),
        parameters,
        parameter_names,
        types,
    })
}

/// The parameter roots the executor evaluated, identified only by the exact
/// product request invocation selected by the caller (FSpec FR-207-AC-13).
#[implements("FSpec-FR-207-AC-13")]
fn function_parameter_paths(
    request: &ReplayRequest,
    parameter_names: &[String],
) -> Vec<RuntimeValuePath> {
    let Some(invocation) = request.invocation() else {
        return Vec::new();
    };
    let Some(observation) = request.observation() else {
        return Vec::new();
    };
    parameter_names
        .iter()
        .map(|parameter| RuntimeValuePath {
            observation: filament_semantic_value::value_path::ObservationIdentity {
                authority: observation.authority.clone(),
                identity: observation.identity.clone(),
            },
            subject: ValuePathSubject::Invocation {
                invocation: InvocationIdentity::Document(invocation.clone()),
                binding: InvocationBinding::Parameter(parameter.clone()),
            },
            steps: Vec::new(),
        })
        .collect()
}

/// The call's arguments in declared parameter order (ADR-013 O-25, C-11):
/// an `Input` source's assignments joined by parameter node id, or a
/// `Witness` source's transcript decoded against one binding per
/// parameter, each naming the parameter's node id and declared type.
fn arguments(
    call: &Selected,
    source: &ReplaySource,
    obligation: ObligationIdentity,
    roots: Option<&BTreeSet<NodeKey>>,
) -> Result<Vec<WitnessValue>, ReplayRefusal> {
    arguments_for_parameters(&call.parameters, &call.types, source, obligation, roots)
}

/// Join a replay source to an admitted function signature. Both source-recompiled
/// and strict checked-package routes use the same node-key ordering and witness
/// decoding rules; the caller supplies the signature projected by its package
/// admission path.
#[implements("FSpec-FR-323-AC-51")]
fn arguments_for_parameters(
    parameters: &[NodeKey],
    types: &[ValueType],
    source: &ReplaySource,
    obligation: ObligationIdentity,
    roots: Option<&BTreeSet<NodeKey>>,
) -> Result<Vec<WitnessValue>, ReplayRefusal> {
    // FR-098 "Application claim: unread parameters": a parameter outside the
    // claim's extent roots, of type `Boolean` or an integer type, may be left
    // unbound and takes its nearest-to-zero value.
    let filled = |position: usize| -> Option<WitnessValue> {
        let unread = roots.is_some_and(|roots| {
            parameters
                .get(position)
                .is_some_and(|parameter| !roots.contains(parameter))
        });
        if !unread {
            return None;
        }
        match types.get(position)? {
            ValueType::Boolean => Some(WitnessValue::Boolean(false)),
            ValueType::Integer => Some(WitnessValue::Integer(0)),
            ValueType::Int(interval) => {
                let nearest = if interval.contains(&filament_exact::Integer::zero()) {
                    filament_exact::Integer::zero()
                } else if interval.lower() > &filament_exact::Integer::zero() {
                    interval.lower().clone()
                } else {
                    interval.upper().clone()
                };
                // A bound beyond `i128` has no `WitnessValue`; the parameter then stays unbound.
                Some(WitnessValue::Integer(nearest.to_string().parse().ok()?))
            }
            _ => None,
        }
    };
    let values = match source {
        ReplaySource::Input(assignments) => {
            let mut values: Vec<Option<WitnessValue>> = std::iter::repeat_with(|| None)
                .take(parameters.len())
                .collect();
            for assignment in assignments {
                let position = parameters
                    .iter()
                    .position(|parameter| *parameter == assignment.parameter)
                    .ok_or_else(|| ReplayRefusal::UnknownParameter(assignment.parameter.clone()))?;
                let slot = values
                    .get_mut(position)
                    .ok_or_else(|| ReplayRefusal::UnknownParameter(assignment.parameter.clone()))?;
                if slot.replace(assignment.value.clone()).is_some() {
                    return Err(ReplayRefusal::DuplicateArgument(
                        assignment.parameter.clone(),
                    ));
                }
            }
            values
                .into_iter()
                .zip(parameters)
                .enumerate()
                .map(|(position, (value, parameter))| {
                    value
                        .or_else(|| filled(position))
                        .ok_or_else(|| ReplayRefusal::UnboundParameter(parameter.clone()))
                })
                .collect::<Result<Vec<_>, _>>()?
        }
        ReplaySource::ClaimFree => {
            if let Some(parameter) = parameters.first() {
                return Err(ReplayRefusal::UnboundParameter(parameter.clone()));
            }
            Vec::new()
        }
        ReplaySource::Witness(witness) => {
            let bindings = parameters
                .iter()
                .zip(types)
                .enumerate()
                .map(|(position, (parameter, value_type))| {
                    Ok(WitnessBinding {
                        parameter: parameter.clone(),
                        value_type: witness_type(position, value_type)?,
                    })
                })
                .collect::<Result<Vec<_>, ReplayRefusal>>()?;
            let decoded = witness
                .decode_optional(&bindings, |binding| {
                    parameters
                        .iter()
                        .position(|parameter| parameter == &binding.parameter)
                        .is_some_and(|position| filled(position).is_some())
                })
                .map_err(|refusal| ReplayRefusal::Witness {
                    obligation,
                    refusal,
                })?;
            decoded
                .into_iter()
                .enumerate()
                .map(|(position, value)| {
                    value.or_else(|| filled(position)).ok_or_else(|| {
                        ReplayRefusal::Fault(InternalFault::new(
                            "replay",
                            "optional-witness-binding-is-filled",
                        ))
                    })
                })
                .collect::<Result<Vec<_>, _>>()?
        }
        ReplaySource::ObservedTemporal(_) => {
            return Err(ReplayRefusal::Fault(InternalFault::new(
                "replay",
                "observed-temporal-source-dispatched-by-replay-facade",
            )));
        }
        ReplaySource::ModelGraph(_) => {
            return Err(ReplayRefusal::Fault(InternalFault::new(
                "replay",
                "state-graph-source-dispatched-by-replay-facade",
            )));
        }
        ReplaySource::ProtocolAnalysis(_) => {
            return Err(ReplayRefusal::Fault(InternalFault::new(
                "replay",
                "protocol-analysis-source-dispatched-by-protocol-replay",
            )));
        }
        ReplaySource::ModelTrace => return Err(ReplayRefusal::WrongModelGraphEntry),
        ReplaySource::Hybrid(_) => {
            return Err(ReplayRefusal::Fault(InternalFault::new(
                "replay",
                "hybrid-source-dispatched-by-replay-facade",
            )));
        }
    };
    Ok(values)
}

/// The witness type a parameter of `value_type` is read as: `Boolean` for
/// `Boolean`, `I128` for an integer type, and `Canonical` (a witness value
/// text) for every other value type, the native `UUID` and `Timestamp`
/// included. A `Population<T>` and a `Map` are not values, and a
/// `BoundedQuantity` and `CarriedQuantity` have no native binding
/// (`argument_value` refuses them too), so none has a witness form and each
/// refuses `WrongValueKind` before the call.
fn witness_type(
    parameter: usize,
    value_type: &ValueType,
) -> Result<WitnessValueType, ReplayRefusal> {
    match value_type {
        ValueType::Boolean => Ok(WitnessValueType::Boolean),
        ValueType::Integer | ValueType::Int(_) => Ok(WitnessValueType::I128),
        ValueType::Rational(_)
        | ValueType::Decimal(_)
        | ValueType::Float(_)
        | ValueType::Quantity(_)
        | ValueType::String
        | ValueType::Text(_)
        | ValueType::Enum(_)
        | ValueType::Option(_)
        | ValueType::Composite(_)
        | ValueType::Collection(_)
        | ValueType::Reference(_)
        | ValueType::Bytes
        | ValueType::JsonObject
        | ValueType::Uuid
        | ValueType::Timestamp => Ok(WitnessValueType::Canonical),
        ValueType::Map(_)
        | ValueType::BoundedQuantity(_)
        | ValueType::CarriedQuantity(_)
        | ValueType::ClockReference
        | ValueType::Population(_) => Err(ReplayRefusal::Input(InputRefusal::WrongValueKind {
            parameter,
        })),
    }
}

/// The replay's charges: what `meter` consumed of each counter.
#[doc(hidden)]
pub fn consumed(meter: &Meter) -> ScalarLimits {
    charges(
        LimitKind::ALL
            .iter()
            .map(|kind| (*kind, meter.consumed(*kind))),
    )
}

/// Per-counter consumed totals as a replay result's charges: one
/// [`ScalarLimits`] member per [`LimitKind`], zero where none is given.
#[doc(hidden)]
pub fn charges(consumed: impl IntoIterator<Item = (LimitKind, u64)>) -> ScalarLimits {
    let mut charges = ScalarLimits {
        integer_bits: 0,
        decimal_digits: 0,
        scale_expansion: 0,
        text_input_bytes: 0,
        text_scalars: 0,
        normalized_scalars: 0,
        unit_edges: 0,
        value_occurrences: 0,
        work_units: 0,
        result_units: 0,
        projection_bytes: 0,
    };
    for (kind, amount) in consumed {
        let counter = match kind {
            LimitKind::IntegerBits => &mut charges.integer_bits,
            LimitKind::DecimalDigits => &mut charges.decimal_digits,
            LimitKind::ScaleExpansion => &mut charges.scale_expansion,
            LimitKind::TextInputBytes => &mut charges.text_input_bytes,
            LimitKind::TextScalars => &mut charges.text_scalars,
            LimitKind::NormalizedScalars => &mut charges.normalized_scalars,
            LimitKind::UnitEdges => &mut charges.unit_edges,
            LimitKind::ValueOccurrences => &mut charges.value_occurrences,
            LimitKind::WorkUnits => &mut charges.work_units,
            LimitKind::ResultUnits => &mut charges.result_units,
            LimitKind::ProjectionBytes => &mut charges.projection_bytes,
            // Evaluation-session high-water state is not an FR-255 scalar
            // accounting counter and has no replay charge field.
            LimitKind::LiveOccurrences => continue,
        };
        *counter = amount;
    }
    charges
}

#[cfg(test)]
pub(crate) mod tests;

#[cfg(test)]
mod carried_quantity_tests {
    use super::{witness_type, InputRefusal, ReplayRefusal};
    use ix_trace_rs::trace;

    fn carried() -> filament_exact::ValueType {
        let unit = filament_exact::UnitId::declared(
            filament_exact::NodeKey::new(
                "fixture",
                vec![filament_exact::PathSegment::Text("unit".into())],
                5,
            )
            .expect("a key"),
        );
        let domain = filament_exact::IntegerInterval::spanning(
            filament_exact::Integer::from(-2_i64),
            filament_exact::Integer::from(2_i64),
        );
        filament_exact::ValueType::CarriedQuantity(std::sync::Arc::new(
            filament_exact::CarriedQuantityType::new(
                unit,
                filament_exact::QuantityCarrier::Integer {
                    domain,
                    rounding: filament_exact::RoundingMode::Exact,
                },
            ),
        ))
    }

    /// FR-497: a carried quantity has no native binding, so no witness form;
    /// it refuses `WrongValueKind` before the call.
    #[trace("FR-497-AC-2")]
    #[test]
    fn a_carried_quantity_parameter_has_no_witness_form() {
        assert!(matches!(
            witness_type(3, &carried()),
            Err(ReplayRefusal::Input(InputRefusal::WrongValueKind {
                parameter: 3
            }))
        ));
    }
}

#[cfg(test)]
mod clock_reference_tests {
    use super::witness_type;
    use filament_exact::ValueType;
    use ix_trace_rs::trace;

    /// FR-230-AC-71: a clock-place reference has no witness form; the call
    /// refuses `WrongValueKind` before it runs.
    #[trace("FR-230-AC-71", "TC-3084")]
    #[test]
    fn a_clock_reference_parameter_has_no_witness_form() {
        assert!(witness_type(0, &ValueType::ClockReference).is_err());
    }
}
