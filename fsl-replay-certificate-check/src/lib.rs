// SPDX-License-Identifier: AGPL-3.0-or-later
//! The independent certificate checks (FR-1051): zone, probability, state-graph,
//! closed-form, plan and refinement certificates, recomputed with this crate's
//! own code.
//!
//! Its checker files name no item of the producer crates (`fsl-engine-*`,
//! `fsl-analyze`); `arch-lint trusted-base` enforces that rule file by file.
//! The crate also decodes replay requests ([`request`]) and defines the hybrid
//! provider interface `hybrid::HybridProvider`. It is ADR-039 rank 2 of the
//! replay crates, and the `fsl-replay` facade re-exports the items consumers
//! name.

#![forbid(unsafe_code)]

#[cfg(test)]
extern crate self as fsl_replay_certificate_check;

macro_rules! test_support_public {
    ($fallback:vis, $(#[$attr:meta])* enum $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub enum $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback enum $($item)*
    };
    ($fallback:vis, $(#[$attr:meta])* struct $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub struct $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback struct $($item)*
    };
    ($fallback:vis, $(#[$attr:meta])* fn $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub fn $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback fn $($item)*
    };
}

pub mod certificate;
pub mod contract_check;
pub mod execute;
pub mod hybrid;
pub mod hybrid_replay;
pub mod model_check;
pub mod not_digitisable;
pub mod probability_certificate;
pub mod probability_certificate_wire;
pub mod refinement;
pub mod request;
pub mod settlement_diagnostics;
/// Read plugin evidence and the base result vocabulary.
pub mod proof_result {
    pub(crate) use fsl_replay_base::proof_result::*;
    pub mod plugin_read;
}

use fsl_foundation::task_transition::{
    TaskProductTransition, TaskTransitionAction, TaskTransitionIdentity,
};
use fsl_package_base::obligation_identity::ModelIdentity;
use fsl_package_base::obligation_identity::ObligationIdentity;
use fsl_replay_base::{
    bounds, exact_probabilistic, fault, id_text, identity, limits, plan_certificate_transport,
    product_action, reference_budget, reference_codec, result, shared_wire, solver_status,
    supplied_limits, target, task_transition, timed, witness, witness_entry_name,
    written_operation,
};
use fsl_replay_spine::{build_inventory, replay_model_input, scalar};

mod outcome {
    pub(crate) use counterexample::{
        binding_wire, protocol_step_members_with, write_protocol_temporal, write_temporal, Derived,
        ProtocolCounterexampleWire, ProtocolWire, ProtocolWireKind,
    };
    pub(crate) use fsl_replay_base::outcome::{counterexample, hint, ItemLabel, WireLocus};
}
mod spine;
mod state_key;
mod trace_refusal;

use crate::proof_result::certificate_refusals::TaskProductKeyRefusal;
use crate::proof_result::claim_forms::{ProbabilisticSchedulerChoice, ProbabilityBoundSide};
use crate::proof_result::closed_form_outcome::ClosedFormOutcome;
use certificate::closed_form::recompute::{recompute, ClosedFormCheck};
use certificate::closed_form::task_set::{
    ClosedFormScheduleClaim, ClosedFormTask, ScheduleSubject, TaskSetRefusal,
};
use certificate::closure::CertificateRejection;
use certificate::subject::{CheckedSubject, ModelTraceSubject, SubjectPackage};
use certificate::task_product::replay_task_product_trace;
use certificate::zone_certificate::TaskReplayResourceRefusal;
use certificate::CertificateRule;
use probability_certificate::witness::ProbabilisticCounterexample;
use exact_probabilistic::{
    ExactProbBuildIssue, ProbabilityWitnessStep,
};
use filament_exact::Cancel;
use fsl_foundation::QualifiedName;
use fsl_replay_base::model_check::counterexample::{
    ClaimPredicate, Lasso, ModelStep, TemporalCounterexample, UndefinedEvaluation, UndefinedLocus,
    UndefinedSite,
};
use fsl_replay_base::model_check::limits::meter_bound;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_base::model_check::replay::vocabulary::HandoffSupply;
use model_check::replay::ModelTraceReplayResult;
use fsl_replay_base::model_check::state_graph::StateGraphPropertyForm;
use fsl_replay_base::proof_result::certificate_locus::CertificateLocus;
use fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal;
use fsl_replay_base::model_check::counterexample::refinement::{
    MappingRowRef, ObjectKey, ObservationField, ObservationLabel, RefinementFailure,
    StepArgument, StepRejection, TerminalSuccessDirection,
};
use fsl_replay_base::proof_result::refinement_values::RefinementTraceSettlement;
use fsl_replay_base::proof_result::{
    ExactEntry, ExactOrBounds, InconclusiveCause,
};
use fsl_replay_base::probability_certificate_data::ExactProbabilityValue;
use fsl_replay_base::result::terminal_data::IncompleteCause;
use hybrid_replay::CertificateRefusal as HybridCertificateRefusal;
use identity::DefinitionSourceRef;
use limits::model_check_limits::{ExactProbLimits, ModelCheckLimits};
use limits::spine_limits::StageLimits;
use limits::{AccountingLimits, CertificateCheckLimits};
use model_check::refinement_replay::{ProtocolAssumptionReplaySettlement, RefinementReplayRequest};
use model_check::replay::read_native_protocol_node_key;
use not_digitisable::{
    digital_closed_constraint, not_digitisable_from_state_graph, NotDigitisable,
};
use outcome::counterexample::{
    task_source_transition_wire, CounterexampleWireError, ModelCounterexampleWire,
    ProtocolWireStep, TemporalCounterexampleReadRefusal,
};
use probability_certificate::{
    digital_probability_product_key, ActivationPhase,
    CertificateRole, ClaimClock, ClockPlace, Corner, DigitalProductKeyInput, DigitalTail,
    ExactProbabilityCertificateCheck, GeneralLongRunControl, GeneralLongRunDocument,
    LongRunOptimization, LongRunPolicyChoice, LongRunPolicyRow, LongRunProbabilityComponent,
    MonitorMember, ProbabilityCertificateLocus, ProbabilityCertificatePart,
    ProbabilityCertificateRejection, ProbabilityCertificateRule, ProbabilityConditional,
    ProbabilityDocumentLimit, ProbabilityKeyAdmission, ProbabilityLimitReading,
    ProbabilityPackageRequest, ProbabilityProductKey, ProbabilitySourceError,
    ProbabilitySourceLimits, ProbabilityWitnessError, ProbabilityWitnessReplay, RegionClock,
    RegionKey, ReproducedProbabilityWitness,
};
use product_action::{
    ClassDelta, FreeDelay, FreeDelayActionRow, FreeDelayRow, ProductAction, Schedule,
};
use reference_codec::{ReferenceCodecError, ReferenceScope};
use refinement::read::vocabulary::{RefinementRead, RefinementWorld};
use refinement::{OpenArgumentRows, SubjectRefusal};
use request::{
    ByteProvision, PackageMemberCause, ReplayPackage, ReplayPackageAdmissionRefusal, ReplayRequest,
    ReplayRequestRefusal,
};
use result::{
    CauseCodecError, DecidingElement, DisagreementCause, ReplayResultVerdict,
    SeparatingWitnessRecord,
};
use spine::CompileRefusal;
use witness::EnvelopeSource;

#[cfg(test)]
use fsl_package_base::{CheckedPackage, EmitLimits, V2ReadLimits};
#[cfg(test)]
use fsl_replay_spine::spine::timed_fixture;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/world/inputs.rs"]
mod shared_world;

#[cfg(test)]
pub(crate) use fsl_replay_base::test_support;

#[cfg(test)]
extern crate self as fsl_replay;

#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/timed_world/inputs.rs"]
mod timed_world;

// ADR-020 §8 CasRefinesCounter fixture, compiled once for every unit test
// module that reads it.
#[cfg(test)]
#[path = "../../tests/support/refinement_cas.rs"]
mod refinement_cas;

#[cfg(test)]
#[allow(
    dead_code,
    reason = "private checker tests reuse only concrete timed hand models"
)]
#[path = "../../fsl-analyze/tests/support/timed_hand_models.rs"]
mod timed_hand_models;

#[cfg(test)]
#[path = "../../examples/config-version/spine_unit.rs"]
mod reference_fixture;
#[cfg(test)]
use crate::probability_certificate::document::key::{
    activated_product_key, activated_product_key_with_budget,
};
#[cfg(test)]
use crate::proof_result::claim_forms::SubsystemBoundKind;
#[cfg(test)]
use crate::reference_codec::{TaskProductReferenceError, ZoneCertificateReferenceError};
#[cfg(test)]
use bounds::ReplayLimits;
#[cfg(test)]
use certificate::simulation::SimulationCertificateRequest;
#[cfg(test)]
use certificate::task_product::{
    TaskArrivalKind, TaskProductCertificate, TaskQueueBound, TaskTransitionTemplateWire,
};
#[cfg(test)]
use certificate::zone::{LuBounds, Zone};
#[cfg(test)]
use certificate::zone_certificate::retention::ZoneCertificateScope;
#[cfg(test)]
use certificate::zone_certificate::{CertEdge, CertNode, ZoneCertificate};
#[cfg(test)]
use execute::compilation::fixtures::{compile as compile_fixture, compile_package};
#[cfg(test)]
use execute::ReplayRefusal;
#[cfg(test)]
use filament_exact::CancelCause;
#[cfg(test)]
use fsl_foundation::SourceIdentity;
#[cfg(test)]
use fsl_replay_base::heavy_test;
#[cfg(test)]
use fsl_replay_base::model_check::item::CheckItem;
#[cfg(test)]
use fsl_replay_base::model_check::state_graph::GraphEvidenceEnvelope;
#[cfg(test)]
use fsl_replay_base::model_check::subject_identity::SubjectIdentity;
#[cfg(test)]
use fsl_replay_base::proof_result::{Extremum, TerminalRecord};
#[cfg(test)]
use fsl_replay_base::result::terminal_data::ExactRational;
#[cfg(test)]
use hybrid::hybrid_plugin_proof_record;
#[cfg(test)]
use limits::model_check_limits::ProbabilityDocumentIoLimits;
#[cfg(test)]
use model_check::replay::materialize_recording_read_json_with_ordinary_items;
#[cfg(test)]
use probability_certificate::{
    read_value_bounds_measure_certificate, write_value_bounds_measure_certificate, BoundMembers,
    DigitalClockKey, DigitalDeadlineKey, LongRunProbabilityDocument, ProbabilityDocumentError,
    ProbabilityDocumentLimits, ProbabilityDocumentPathSegment, ProbabilityDocumentWireLocus,
    ValueBoundsMeasureCertificate,
};
#[cfg(test)]
use product_action::ProductActionRefusal;
#[cfg(test)]
use reference_codec::{ReferenceCodec, ReferenceOutputError};
#[cfg(test)]
use refinement::SourceRefinement;
#[cfg(test)]
use refinement::{AbstractInitial, ProtocolPathNode, ProtocolPathRef, ProtocolTrace};
#[cfg(test)]
use request::decoder::to_wire as replay_request_to_wire;
#[cfg(test)]
use spine::RequestClocks;
#[cfg(test)]
use spine::{
    compile::{CompileRequest, CompileUnit},
    DependencyInput,
};
#[cfg(test)]
use target::{ModelSubjectTarget, ReplayEntry};
#[cfg(test)]
use task_transition::TaskTransitionTemplate;
#[cfg(test)]
use test_support::{
    adm, fixture_effective, fixture_node, fixture_universe, pn, test_invocation_ref,
};
#[cfg(test)]
use witness::{NoPayload, WitnessEnvelope, WitnessPacket};
#[cfg(test)]
use written_operation::OperationIdentities;

#[cfg(test)]
mod timed_fixture_tests {
    use super::{shared_world, timed_fixture::Prepared, timed_hand_models, timed_world};
    use filament_semantic_value::checking::CheckMode;
    use fsl_semantics::check::{
        CheckCause, ExcludedClauseForm, SourcePreparedCheckRefusal, TemporalCause,
    };
    use ix_trace_rs::trace;

    #[trace("FR-230-AC-50")]
    #[test]
    fn prepared_fixture_cannot_suppress_an_excluded_clock_guard() {
        let document = timed_world::document(&["x"], &[("read", &[])]);
        let packages = fsl_model_intake::package_input([document.as_slice()]).unwrap();
        let prepare = |lower| {
            let body = format!(
                "{}pre ReadReady using v on M::Call::read {{ self.x >= {lower} ms or self.phase > 0 }}\n",
                timed_world::DENSE
            );
            let unit =
                timed_world::unit_text(timed_world::PACKAGE, timed_hand_models::PROFILES, &body);
            let mut declarations = shared_world::declarations(
                &unit,
                &shared_world::UnitSource {
                    authority: "test",
                    identity: "fr-239",
                    path: "fr-239.native",
                },
                "package",
                &packages,
                shared_world::OperationClauses::Parsed,
                Vec::new(),
            )
            .expect("the timed guard assembles");
            declarations.emit_unwritten_timed_members = true;
            declarations.emit_unwritten_protocols = true;
            declarations.emit_unwritten_refinements = true;
            Prepared::check(declarations, CheckMode::Linked)
        };
        let Err(SourcePreparedCheckRefusal::Check(refusals)) = prepare(1) else {
            panic!("a data-only disjunct must be refused before linking");
        };
        assert!(refusals.iter().any(|r| matches!(
            &*r.cause,
            CheckCause::Temporal(cause) if matches!(
                &**cause,
                TemporalCause::ExcludedClauseForm { form: ExcludedClauseForm::DataOnlyDisjunct, .. }
            )
        )), "{refusals:?}");
        prepare(0)
            .unwrap_or_else(|_| panic!("all clocks meet the zero bound"))
            .link()
            .expect("the admitted guard links with its original budget");
    }
}
