// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_exact::{Cancel, CancelCause, ValueLimits};
use fsl_foundation::budget::{
    BudgetStop, DiagnosticCause, DiagnosticGrant, DiagnosticStop, DiagnosticWarningStream,
    VerdictCancellation,
};
use ix_trace_rs::trace;

#[trace("FR-226-AC-13", "FSpec-FR-331-AC-79", "FSpec-FR-331-AC-82")]
#[test]
fn native_model_terminal_handoff_keeps_stream_storage_and_verdict_phase() {
    let outcome = ModelCheckOutcome::<ModelTransition>::BoundReached {
        depth: 0,
        stats: RunStats::default(),
    };
    let mut request_owner = unlimited_test_output_owner();
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let mut eval = fsl_eval::context::EvalContext::route_root(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.session_bytes",
        },
    );
    let mut record = settle(
        outcome,
        &ModelCheckLimits::default(),
        &mut request_owner,
        &mut eval,
        |_, _, _| panic!("a bound-reached verdict has no certificate to check"),
        |_, _, _| panic!("a bound-reached verdict has no counterexample to replay"),
    )
    .expect("bound-reached outcome settles");
    let caller = Cancel::new();
    let snapshot = VerdictCancellation::capture(&caller);
    store_model_record_cancellation(&mut record, Some(snapshot));
    let limits = filament_canonical::Limits::new(1024);
    let load = ModelTransition::new(r#""Cell::load""#.to_owned(), None, vec![], limits)
        .expect("canonical native transition");
    let store = ModelTransition::new(r#""Cell::store""#.to_owned(), None, vec![], limits)
        .expect("canonical native transition");
    record.warnings = vec![RecordWarning::LoadBufferingShape {
        load: load.clone(),
        store: store.clone(),
    }]
    .into();
    let pair_bytes = u64::try_from(
        std::mem::size_of::<RecordWarning>() + load.retained_bytes() + store.retained_bytes(),
    )
    .expect("finite fixture payload");
    let retained_bytes =
        fsl_replay_base::shared_wire::diagnostic::DiagnosticStreamReservation::retained_bytes()
            + pair_bytes;
    let grant = DiagnosticGrant {
        retained_bytes,
        scalar_limits: ValueLimits {
            integer_bits: 0,
            decimal_digits: 0,
            scale_expansion: 0,
            text_input_bytes: 0,
            text_scalars: 0,
            normalized_scalars: 0,
            unit_edges: 0,
            value_occurrences: 0,
        },
        max_candidates: 0,
    };
    let owner = grant.budget(&caller);
    let reservation =
        fsl_replay_base::shared_wire::diagnostic::DiagnosticStreamReservation::new(&owner)
            .expect("admit the shared envelope before diagnostic work");
    owner
        .retain(pair_bytes)
        .expect("admit pair storage before retaining it");
    let warnings = vec![RecordWarning::LoadBufferingShape { load, store }];
    let pair_storage = warnings.as_ptr();
    owner.cancel(CancelCause::Deadline);
    let stop = owner
        .retain(1)
        .expect_err("the diagnostic owner preserves its original cancellation");
    assert!(matches!(stop, BudgetStop::Cancelled(CancelCause::Deadline)));
    let cause = DiagnosticCause::from_native(DiagnosticStop::Budget(stop), None, &grant)
        .expect("preserve the actual native denial by move");
    record.load_buffering_diagnostics =
        Some(reservation.finish(DiagnosticWarningStream::Incomplete {
            warnings,
            cause,
            usage: owner.usage(),
        }));
    let usage_before = owner.usage();
    let terminal = model_terminal(record, RequestIndex::new(7), BackendId::new("en-1"))
        .expect("actual native record projects to its terminal record");
    assert!(matches!(
        terminal.value(),
        TerminalValue::Inconclusive(InconclusiveCause::BoundReached { depth: 0 })
    ));
    assert_eq!(terminal.verdict_cancellation(), Some(snapshot));
    assert_eq!(
        terminal
            .verdict_cancellation()
            .expect("phase authority")
            .cause(),
        None
    );
    assert_eq!(
        terminal.warnings().count(),
        1,
        "stream pairs are not duplicated into legacy warnings"
    );
    assert!(matches!(
        terminal.warnings().next(),
        Some(fsl_replay_base::proof_result::RecordedWarningView::LoadBufferingShape { .. })
    ));
    let stream = terminal
        .load_buffering_diagnostics()
        .expect("original stream");
    let DiagnosticWarningStream::Incomplete {
        warnings,
        cause,
        usage,
    } = stream.native()
    else {
        panic!("an incomplete prefix cannot become complete");
    };
    assert_eq!(
        warnings.as_ptr(),
        pair_storage,
        "terminal projection does not clone the pair vector"
    );
    assert!(matches!(
        cause.native_stop(),
        Some(DiagnosticStop::Budget(BudgetStop::Cancelled(
            CancelCause::Deadline
        )))
    ));
    assert_eq!(*usage, usage_before);
    assert_eq!(
        owner.usage(),
        usage_before,
        "projection consumes no new diagnostic allowance"
    );
    assert_eq!(usage.retained_bytes, retained_bytes);
    assert_eq!(caller.cause(), None);
}

#[trace("FR-226-AC-13", "FR-276-AC-4", "FSpec-FR-331-AC-82")]
#[test]
fn native_model_terminal_handoff_moves_zero_grant_stream_on_genuine_cancellation() {
    let caller = Cancel::new();
    let limits = ValueLimits {
        integer_bits: 0,
        decimal_digits: 0,
        scale_expansion: 0,
        text_input_bytes: 0,
        text_scalars: 0,
        normalized_scalars: 0,
        unit_edges: 0,
        value_occurrences: 0,
    };
    let grant = DiagnosticGrant {
        retained_bytes: 0,
        scalar_limits: limits,
        max_candidates: 0,
    };
    let owner = grant.budget(&caller);
    caller.cancel(CancelCause::Requested);
    let source = caller.cause().expect("actual verdict cancellation");
    let snapshot = VerdictCancellation::capture(&caller);
    let outcome = ModelCheckOutcome::<ModelTransition>::Stopped {
        stop: crate::settling::cancellation_stop(source),
        stats: RunStats::default(),
    };
    let mut request_owner = unlimited_test_output_owner();
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let mut eval = fsl_eval::context::EvalContext::route_root(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.session_bytes",
        },
    );
    let mut record = settle(
        outcome,
        &ModelCheckLimits::default(),
        &mut request_owner,
        &mut eval,
        |_, _, _| panic!("cancelled work has no proof"),
        |_, _, _| panic!("cancelled work has no counterexample"),
    )
    .expect("cancelled outcome settles");
    store_model_record_cancellation(&mut record, Some(snapshot));
    let diagnostic_stop = owner
        .retain(1)
        .expect_err("diagnostics observe the actual request cancellation without polling it");
    let cause = DiagnosticCause::from_native(DiagnosticStop::Budget(diagnostic_stop), None, &grant)
        .expect("move the original fixed native cause");
    let usage = owner.usage();
    record.load_buffering_diagnostics = Some(
        fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream::from_inline(
            DiagnosticWarningStream::Incomplete {
                warnings: vec![],
                cause,
                usage,
            },
        )
        .expect("zero-grant cancellation needs no shared allocation"),
    );
    let terminal =
        cancelled_model_terminal(record, RequestIndex::new(4), BackendId::new("en-1"), source);
    assert_eq!(terminal.verdict_cancellation(), Some(snapshot));
    assert!(matches!(
        terminal.value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
    let stream = terminal
        .load_buffering_diagnostics()
        .expect("cancellation cannot drop the stream");
    let DiagnosticWarningStream::Incomplete {
        warnings,
        cause,
        usage: actual,
    } = stream.native()
    else {
        panic!("a denied diagnostic charge cannot become complete");
    };
    assert!(warnings.is_empty());
    assert!(matches!(
        cause.native_stop(),
        Some(DiagnosticStop::Budget(BudgetStop::Cancelled(
            CancelCause::Requested
        )))
    ));
    assert_eq!(*actual, usage);
    assert_eq!(owner.usage(), usage);
    assert_eq!(usage.retained_bytes, 0);
}

#[trace("FR-226-AC-13", "FR-276-AC-4")]
#[test]
fn native_model_terminal_handoff_keeps_genuine_verdict_cancellation() {
    let caller = Cancel::new();
    caller.cancel(CancelCause::Requested);
    assert!(caller.poll(), "the verdict phase observes the cancellation");
    let source = caller.cause().expect("original verdict-phase denial");
    let outcome = ModelCheckOutcome::<ModelTransition>::Stopped {
        stop: crate::settling::cancellation_stop(source),
        stats: RunStats::default(),
    };
    let mut request_owner = unlimited_test_output_owner();
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let mut eval = fsl_eval::context::EvalContext::route_root(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.session_bytes",
        },
    );
    let mut record = settle(
        outcome,
        &ModelCheckLimits::default(),
        &mut request_owner,
        &mut eval,
        |_, _, _| panic!("cancelled work produced no proof"),
        |_, _, _| panic!("cancelled work produced no counterexample"),
    )
    .expect("cancelled outcome settles");
    let snapshot = VerdictCancellation::capture(&caller);
    store_model_record_cancellation(&mut record, Some(snapshot));
    let terminal = model_terminal(record, RequestIndex::new(2), BackendId::new("en-1"))
        .expect("cancelled native settlement projects unchanged");
    assert!(matches!(
        terminal.value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
    assert_eq!(terminal.verdict_cancellation(), Some(snapshot));
    assert_eq!(
        terminal
            .verdict_cancellation()
            .expect("actual snapshot")
            .cause(),
        Some(CancelCause::Requested)
    );
    assert!(
        terminal.load_buffering_diagnostics().is_none(),
        "the model-only settlement has no protocol diagnostic producer"
    );
}

#[trace("FR-1051-AC-42", "FR-1051-AC-43")]
#[test]
fn warning_precheck_stop_returns_original_holds_source_and_typed_stop() {
    use filament_exact::{Cancel, CancelCause};
    use fsl_foundation::stop_record::StopCause;
    use fsl_replay_base::certificate::closure::vocabulary::ProtocolCertificateRequest;
    use fsl_replay_base::certificate::subject::vocabulary::{
        CheckedSubject, ProtocolCheckSubject, SubjectBinding, SubjectPackage,
    };
    use fsl_replay_base::model_check::item::OwnedCheckItem;
    use fsl_replay_base::proof_result::proof_certificate::{ClosureCertificate, ProofCertificate};
    use fsl_replay_base::test_support::prelude::FixtureContext;

    let package_fixture = FixtureContext::new();
    let packages = fsl_model_intake::package_input(
        std::iter::empty::<&[u8]>(),
        package_fixture.bounds(),
        package_fixture.storage(),
    )
    .expect("empty domain package input");
    let source = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", "warning-stop"),
        "warning-stop.native",
        b"language \"ix:native\" edition \"1-draft\";\n\
          profile v = \"filament.value.complete/v1\";\n\
          function noop using v(): Boolean pure { true }",
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("fixture parses");
    let unit = fsl_forms::build_unit(&source).expect("fixture builds");
    let subject_limits = fsl_eval::simulation::model::SubjectRunLimits {
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        observation: fsl_semantics::model::observation::ObservationLimits::default(),
        expansion: fsl_eval::simulation::model::ExpansionLimits {
            max_candidates: 100,
        },
        emit: fsl_package::EmitLimits::fixture(),
    };
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &packages,
        subject_limits.normalization,
        package_fixture.bounds(),
        package_fixture.storage(),
    )
    .expect("fixture has no model imports");
    let graph = fsl_semantics::check::PackageDeclarations::assemble(
        source.source().reference().clone(),
        "warning-stop".to_owned(),
        unit,
        models,
        Vec::new(),
        package_fixture.bounds(),
        package_fixture.storage(),
    )
    .expect("fixture assembles")
    .check(
        filament_semantic_value::checking::CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("fixture checks");
    let package = fsl_package::CheckedPackage::link(graph);
    let snapshots = fsl_semantics::model::observation::DocumentProvision::new();
    let subject = ProtocolCheckSubject {
        model: CheckedSubject {
            package: SubjectPackage::Source {
                package: &package,
                read: None,
            },
            binding: SubjectBinding {
                packages: &packages,
                snapshots: &snapshots,
                initial: Vec::new(),
                universe_selectors: Vec::new(),
                universes: Vec::new(),
            },
            limits: subject_limits,
            proof_bounds: Vec::new(),
            expansions: Default::default(),
            reference_budget: None,
        },
        protocol: "unused".to_owned(),
        over: fsl_eval::model_subject::ModelInstance {
            population: filament_checked::key::DeclarationKey {
                package: "warning-stop".to_owned(),
                node: "unused".to_owned(),
            },
            key: "unused".to_owned(),
        },
        roles: Vec::new(),
        capacities: Vec::new(),
        memory: Default::default(),
    };
    let certificate = ProtocolCertificateRequest {
        subject,
        package_provision: Ok(None),
        temporal_clock_selections: &[],
        item: OwnedCheckItem::DeadlockFreedom,
        max_store_buffer: None,
        max_messages: None,
        max_live_instances: None,
    };
    let limits = ModelCheckLimits::default();
    let outcome = ModelCheckOutcome::Holds {
        certificate: ProofCertificate::Closure(ClosureCertificate { states: Vec::new() }),
        stats: RunStats {
            product_states: 7,
            ..RunStats::default()
        },
    };
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let fixture = FixtureContext::new().with_cancel(cancel);
    let mut ctx = EvalContext::route_root(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.session_bytes",
        },
    );
    let mut output_owner = unlimited_test_output_owner();
    let failure = settle_protocol_check_product(
        outcome,
        ProtocolSettlementEvidence {
            limits: &limits,
            certificate: &certificate,
            clocks: None,
        },
        &mut output_owner,
        &mut ctx,
        |_, _, _| panic!("a holding outcome has no replay payload"),
        true,
        Certification::Certified,
    )
    .expect_err("the warning precheck stop must preserve the source outcome");
    let (original, error) = *failure;
    let ModelCheckOutcome::Holds { certificate, stats } = original else {
        panic!("the original holding outcome is returned intact");
    };
    assert!(
        matches!(certificate, ProofCertificate::Closure(ClosureCertificate { states }) if states.is_empty())
    );
    assert_eq!(stats.product_states, 7);
    assert!(matches!(
        error,
        ModelCheckSettlementError::ReplayMaterialization(refusal)
            if matches!(refusal.as_ref(), ReplayRefusal::Stopped(stop) if stop.cause == StopCause::Cancelled)
    ));
}
