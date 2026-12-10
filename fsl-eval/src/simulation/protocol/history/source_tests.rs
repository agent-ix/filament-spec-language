// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native producer/frame component qualification, not a warning-history oracle.

use filament_eval::SessionLimits;
use filament_exact::{Cancel, LimitKind, ScalarLimits, Value};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::budget::{
    BudgetStop, DiagnosticBudget, DiagnosticContextUnavailable, DiagnosticStop,
};
use fsl_foundation::diagnostic::DiagnosticEvaluation;
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::object_environment::{
    ObjectEnvironment, ReferenceOccurrence, ReferenceOrigins,
};
use ix_trace_rs::trace;

use super::admission::ProjectionStop;
use super::bindings::Binding;
use super::producer::{ProducerIndex, Producers, Site};
use super::source::{Source, SourceStop};
use crate::simulation::protocol::ProtocolRefusal;

pub(super) const LIMITS: ScalarLimits = ScalarLimits {
    integer_bits: 100_000,
    decimal_digits: 100_000,
    scale_expansion: 100_000,
    text_input_bytes: 100_000,
    text_scalars: 100_000,
    normalized_scalars: 100_000,
    unit_edges: 100_000,
    value_occurrences: 100_000,
    work_units: 100_000_000,
    result_units: 100_000,
    projection_bytes: 0,
};
pub(super) const SESSION: SessionLimits = SessionLimits {
    live_occurrences: 4096,
    held: 0,
};

pub(super) fn assert_values_equal(actual: &[Value], expected: &[Value]) {
    use filament_exact::{planned_equality_with_plan_with_funding, Meter, Outcome};
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};

    assert_eq!(actual.len(), expected.len(), "native value count");
    let mut meter = Meter::new(LIMITS);
    let mut owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: LIMITS.work_units,
        output_bytes: 100_000_000,
    });
    for (actual, expected) in actual.iter().zip(expected) {
        let compared =
            planned_equality_with_plan_with_funding(actual, expected, &mut meter, &mut |request| {
                owner.admit_value_funding(request)
            });
        match compared {
            Ok(Outcome::Completed(equality)) => assert!(equality.equal(), "native value differs"),
            _ => panic!("funded native test equality did not complete"),
        }
    }
}

pub(super) fn with_fixture(run: impl FnOnce(&CheckedPackage, Value, ReferenceOrigins)) {
    let models = fsl_model_intake::package_input([include_bytes!(
        "../../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("actual selected model");
    let text = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
function echo using v(item: Reference<M::ConfigVersion>): Reference<M::ConfigVersion> pure { item }
protocol Frames using p over (c: M::ConfigVersion) on origin {
  capture saved: Reference<M::ConfigVersion> = echo(c);
  capture flag: Boolean = true;
  capture inverted: Boolean = not flag;
  role Observer on M::ConfigVersion;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}"#;
    with_source(text, &models, |source, model| {
        let reference = model
            .object_reference(
                &filament_checked::key::DeclarationKey {
                    package: "example/config-version".to_owned(),
                    node: "ix://example/config-version/ConfigVersion".to_owned(),
                },
                "c1",
            )
            .expect("actual declared object");
        let population = model
            .populations()
            .into_iter()
            .find(|p| p.key.node == "ix://example/config-version/config_history")
            .expect("actual selected population");
        let population = fsl_semantics::model::key::population_node_key(&population.key)
            .expect("population identity");
        run(
            source,
            Value::Reference(reference),
            ReferenceOrigins::from_occurrences(vec![ReferenceOccurrence {
                path: Vec::new(),
                population,
            }]),
        );
    });
}

/// Parse, select and check an actual caller-authored fixture through the same
/// original native setup. This creates no public evaluator/production port.
pub(super) fn with_source(
    text: &str,
    models: &fsl_semantics::model::intake::ModelPackageInput,
    run: impl FnOnce(&CheckedPackage, &fsl_semantics::model::state::StateModel),
) {
    let parser = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser,
        fsl_foundation::SourceIdentity::new("test", "history-source-frame"),
        "history-source-frame.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("parse");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("authored forms");
    let admitted = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        models,
        ModelNormalizationLimits::default(),
    )
    .expect("native model selection");
    let source = CheckedPackage::link(
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "history-source-frame".to_owned(),
            unit,
            admitted,
            Vec::new(),
        )
        .expect("assembly")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("check"),
    );
    let model = fsl_semantics::model::state::StateModel::new(
        source.graph().model_inputs(),
        source.graph().evaluator_scope().types(),
        models,
        ModelNormalizationLimits::default(),
    )
    .expect("native model");
    run(&source, &model);
}

#[trace("FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn native_source_producer_component_keeps_ordered_values_origins_and_ancestors() {
    with_fixture(|source, value, origins| {
        let request = Cancel::new();
        let _polls = request.count_charges();
        let owner = DiagnosticBudget::new(10_000_000, LIMITS, &request);
        let mut producers = Producers::new(&owner);
        let expected = origins.population().expect("explicit origin").clone();
        let over = producers
            .promote(Site::Over, Some(value), origins, &[])
            .expect("admitted root");
        let protocol = source.graph().protocol("Frames").expect("protocol");
        let observation = ObjectEnvironment::default();
        let native = Source {
            evaluator: source,
            keys: source
                .graph()
                .protocol_node_keys("Frames")
                .expect("actual keys"),
            observation: &observation,
            session: SESSION,
            identity: filament_semantic_value::identity_limits::IdentityLimits::default(),
            owner: &owner,
        };
        let mut roots = vec![Binding::Produced(over)];
        for (index, capture) in protocol.obligations().captures().iter().enumerate() {
            let DiagnosticEvaluation::Completed { value, origins } = native
                .evaluate(&capture.initializer(), &roots, &mut producers)
                .expect("real source production")
            else {
                panic!("capture must complete")
            };
            match index {
                0 => assert_eq!(origins.population(), Some(&expected)),
                1 => assert!(matches!(value, Value::Boolean(true))),
                2 => assert!(matches!(value, Value::Boolean(false))),
                _ => panic!("authored captures"),
            }
            let produced = producers
                .promote(Site::Capture(index), Some(value), origins, &roots)
                .expect("paid production");
            assert_eq!(
                producers.site(produced).expect("site"),
                Some(Site::Capture(index))
            );
            assert_eq!(
                producers.parents(produced).expect("ancestry"),
                Some(roots.as_slice())
            );
            assert!(producers
                .value(produced)
                .expect("actual original value")
                .is_some());
            roots.push(Binding::Produced(produced));
        }
        assert_eq!(
            request.charges(),
            0,
            "diagnostic frame work does not poll verdict authority"
        );
    });
}

#[trace("FR-226-AC-9", "FR-226-AC-16")]
#[test]
fn native_source_producer_component_unavailability_is_lazy_and_occurrence_specific() {
    with_fixture(|source, value, origins| {
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(10_000_000, LIMITS, &request);
        let mut producers = Producers::new(&owner);
        let over = producers
            .promote(Site::Over, Some(value), origins, &[])
            .expect("admitted root");
        let protocol = source.graph().protocol("Frames").expect("protocol");
        let observation = ObjectEnvironment::default();
        let native = Source {
            evaluator: source,
            keys: source
                .graph()
                .protocol_node_keys("Frames")
                .expect("actual keys"),
            observation: &observation,
            session: SESSION,
            identity: filament_semantic_value::identity_limits::IdentityLimits::default(),
            owner: &owner,
        };
        // The following literal producer does not read the rejected capture.
        let roots = [Binding::Produced(over), Binding::Rejected];
        let DiagnosticEvaluation::Completed { value, origins } = native
            .evaluate(
                &protocol.obligations().captures()[1].initializer(),
                &roots,
                &mut producers,
            )
            .expect("unread dependency remains lazy")
        else {
            panic!("literal remains complete")
        };
        assert!(matches!(value, Value::Boolean(true)));
        let flag = producers
            .promote(Site::Capture(1), Some(value), origins, &roots)
            .expect("actual literal production");
        let roots = [
            Binding::Produced(over),
            Binding::Rejected,
            Binding::Produced(flag),
        ];
        let DiagnosticEvaluation::Completed { value, .. } = native
            .evaluate(
                &protocol.obligations().captures()[2].initializer(),
                &roots,
                &mut producers,
            )
            .expect("readable actual flag")
        else {
            panic!("unrelated empty producer is not a guard")
        };
        assert!(matches!(value, Value::Boolean(false)));
        for (binding, expected) in [
            (
                Binding::Rejected,
                DiagnosticContextUnavailable::RequiredProducerContextUnavailable,
            ),
            (
                Binding::Unvisited,
                DiagnosticContextUnavailable::DependencyUnvisited,
            ),
        ] {
            let roots = [Binding::Produced(over), Binding::Rejected, binding];
            let DiagnosticEvaluation::Stopped {
                cause, location, ..
            } = native
                .evaluate(
                    &protocol.obligations().captures()[2].initializer(),
                    &roots,
                    &mut producers,
                )
                .expect("actual missing dependency")
            else {
                panic!("must not substitute a value")
            };
            let DiagnosticStop::ContextUnavailable(actual) = cause else {
                panic!("original context-unavailable stop")
            };
            assert_eq!(actual, expected);
            assert!(
                location.is_some(),
                "the source evaluator retains its genuine failing read"
            );
        }
        let bad = [Binding::Produced(ProducerIndex(usize::MAX))];
        match native.evaluate(
            &protocol.obligations().captures()[0].initializer(),
            &bad,
            &mut producers,
        ) {
            Err(SourceStop::Invariant(ProtocolRefusal::Fault(fault))) => {
                assert_eq!(fault.invariant(), "a-frame-producer-belongs-to-its-request")
            }
            other => panic!("foreign arena index is an actual invariant failure: {other:?}"),
        }
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn native_source_producer_component_retains_original_owned_work_denial() {
    with_fixture(|source, _, _| {
        let request = Cancel::new();
        let mut limits = LIMITS;
        limits.work_units = 0;
        let owner = DiagnosticBudget::new(10_000_000, limits, &request);
        let mut producers = Producers::new(&owner);
        let observation = ObjectEnvironment::default();
        let native = Source {
            evaluator: source,
            keys: source
                .graph()
                .protocol_node_keys("Frames")
                .expect("actual keys"),
            observation: &observation,
            session: SESSION,
            identity: filament_semantic_value::identity_limits::IdentityLimits::default(),
            owner: &owner,
        };
        let body = &source
            .graph()
            .protocol("Frames")
            .expect("protocol")
            .obligations()
            .captures()[1]
            .initializer();
        match native.evaluate(body, &[], &mut producers) {
            Err(SourceStop::Projection(ProjectionStop::Owned(BudgetStop::Accounting(record)))) => {
                assert_eq!(record.limit_kind, LimitKind::WorkUnits);
                assert_eq!(record.limit, 0);
            }
            other => panic!("the original denied inspection charge must survive: {other:?}"),
        }
        assert_eq!(owner.usage().work_units, 0);
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_source_frame_metadata_bounds_preserve_the_detecting_node() {
    with_fixture(|source, _, _| {
        let body = &source
            .graph()
            .protocol("Frames")
            .expect("protocol")
            .obligations()
            .captures()[1]
            .initializer();
        let expected = body.root().location().clone();
        let run = |retained| {
            let request = Cancel::new();
            let _polls = request.count_charges();
            let owner = DiagnosticBudget::new(retained, LIMITS, &request);
            let result = crate::value::evaluate_protocol_slot_diagnostic(
                source,
                body,
                fsl_foundation::diagnostic::ProtocolFrame {
                    frame: Vec::new(),
                    reference_origins: Vec::new(),
                    unavailable: Default::default(),
                    binder_slots: Default::default(),
                },
                &ObjectEnvironment::default(),
                SESSION,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &owner,
            )
            .expect("original native runner");
            assert_eq!(request.charges(), 0);
            (result, owner.usage())
        };
        let (reference, usage) = run(10_000_000);
        assert!(matches!(
            reference,
            DiagnosticEvaluation::Completed {
                value: Value::Boolean(true),
                ..
            }
        ));
        let exact = usage.retained_bytes;
        assert!(exact > 24, "the actual frame/task/value stacks own storage");
        let (denied, _) = run(exact - 1);
        match denied {
            DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::Budget(BudgetStop::Limit(original)),
                location,
                ..
            } => {
                assert_eq!(
                    original.setting(),
                    fsl_foundation::Setting::AnalysisRetainedBytes
                );
                assert_eq!(location.as_ref(), Some(&expected));
            }
            other => {
                panic!("last native stack growth keeps its original stop and point: {other:?}")
            }
        }
        for retained in [exact, exact + 1] {
            let (completed, actual) = run(retained);
            assert!(matches!(
                completed,
                DiagnosticEvaluation::Completed {
                    value: Value::Boolean(true),
                    ..
                }
            ));
            assert_eq!(actual, usage);
        }
        let (zero, zero_usage) = run(0);
        assert!(
            matches!(
                zero,
                DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::Budget(BudgetStop::Limit(_)),
                    location: None,
                    ..
                }
            ),
            "an earlier preparation denial has no invented body point"
        );
        assert_eq!(zero_usage.retained_bytes, 0);
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16", "FR-276-AC-4")]
#[test]
fn native_source_frame_task_work_denial_keeps_the_original_scope_and_point() {
    with_fixture(|source, _, _| {
        let body = &source
            .graph()
            .protocol("Frames")
            .expect("protocol")
            .obligations()
            .captures()[1]
            .initializer();
        let request = Cancel::new();
        let _polls = request.count_charges();
        let mut limits = LIMITS;
        limits.work_units = 0;
        let owner = DiagnosticBudget::new(10_000_000, limits, &request);
        let stopped = crate::value::evaluate_protocol_slot_diagnostic(
            source,
            body,
            fsl_foundation::diagnostic::ProtocolFrame {
                frame: Vec::new(),
                reference_origins: Vec::new(),
                unavailable: Default::default(),
                binder_slots: Default::default(),
            },
            &ObjectEnvironment::default(),
            SESSION,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &owner,
        )
        .expect("original raw runner");
        match stopped {
            DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::Budget(BudgetStop::Accounting(original)),
                location,
                ..
            } => {
                assert_eq!(original.limit_kind, LimitKind::WorkUnits);
                assert_eq!(original.limit, 0);
                assert_eq!(original.consumed, 0);
                assert_eq!(location.as_ref(), Some(body.root().location()));
            }
            other => {
                panic!("actual task scheduling stops under the original work scope: {other:?}")
            }
        }
        assert_eq!(owner.usage().work_units, 0);
        assert_eq!(request.charges(), 0);
    });
}
