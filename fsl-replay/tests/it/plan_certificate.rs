// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 R-64: the replay-side plan checker rejects a false infeasibility
//! certificate over a checked synthesis.

use std::collections::BTreeMap;

use filament_eval::StorageLimits;
use filament_exact::{Cancel, ValueLimits};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::{budget::Budget, intake_limits::IntakeLimits};
use fsl_replay::plan_certificate_transport::{
    CertificateKind, CertificateNodeKey, CertificateObjective, PlanCertificateCheckConfig,
    PlanCertificateEntry, PlanCertificateTransport,
};
use fsl_replay::{
    check_plan_certificate, PlanCertificateCheckFailure, PlanCertificateCheckRequest,
    PlanCertificateCheckStop, PlanCertificateOutcome, PlanCertificateRule,
    PlanCertificateSelection, SourcePlanSelection,
};
use fsl_replay_base::test_support::fixture_storage;
use fsl_replay_spine::route::{route_bounds, route_ctx};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{document_reference, DocumentRef, ObservationLimits};
use ix_trace_rs::trace;
use serde_json::json;

const COUNTER_PACKAGE: &str = "example/plan-counter";

#[trace("FR-1051-AC-16")]
#[test]
fn r64_the_plan_checker_rejects_a_false_infeasibility_certificate() {
    check_initial_only("false", 0, 1, None);
}

#[trace("FR-1051-AC-16")]
#[test]
fn r64_rejects_a_truncated_closure_at_the_initial_state() {
    check_initial_only("false", 0, 0, None);
}

#[trace("FR-1051-AC-16")]
#[test]
fn r64_cannot_hide_a_goal_reachable_after_one_step() {
    check_initial_only("Reach.final.value = 2", 0, 0, None);
}

#[trace("FR-259-AC-7", "FR-755-AC-2")]
#[test]
fn r64_inherits_the_checked_subjects_original_identity_bound() {
    check_initial_only("false", 0, 1, Some(0));
}

fn check_initial_only(goal: &str, min_length: u64, max_length: u64, identity_bound: Option<u64>) {
    let document = filament_specification::published_file(
        "proposals/planning-v1/fixtures/counter/model.semantic-ir.json",
    )
    .expect("FSpec publishes the planning counter model")
    .to_vec();
    let cancel = Cancel::new();
    let limits = ValueLimits {
        integer_bits: 1 << 20,
        decimal_digits: 1 << 20,
        scale_expansion: 1 << 20,
        text_input_bytes: 1 << 20,
        text_scalars: 1 << 20,
        normalized_scalars: 1 << 20,
        unit_edges: 1 << 20,
        value_occurrences: 1 << 20,
    };
    let bounds = route_bounds(limits, &cancel);
    let storage = fixture_storage();
    let packages = fsl_model_intake::package_input([document.as_slice()], &bounds, storage)
        .expect("the counter model package admits");
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        model M = \"example/plan-counter\";\n\
        type Lengths = Int[0, 1];\n\
        synthesis Reach using v grammar M::Counter domain Lengths satisfies { false };\n";
    let unit = unit.replace("false", goal);
    let source = fsl_foundation::SourceIdentity::new("agent-ix", "qsl4491-plan-certificate");
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        source,
        "qsl4491-plan-certificate.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the synthesis unit parses");
    assert!(
        parsed.is_admissible(),
        "diagnostics: {:?}",
        parsed.diagnostics()
    );
    let built = fsl_forms::build_unit(&parsed).expect("the synthesis unit forms build");
    let models = fsl_semantics::model::intake::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        &bounds,
        storage,
    )
    .expect("the model selection admits")
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_form(
            &fsl_cst::ParserContext::new(),
            text,
            fsl_cst::SyntaxLimits::default(),
            &filament_exact::Cancel::new(),
        )
    })
    .expect("the operation clauses parse");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "qsl4491-plan-certificate".to_owned(),
        built,
        models,
        Vec::new(),
        &bounds,
        storage,
    )
    .expect("the synthesis package assembles");
    let mut source_owner = fsl_package::UseEmissionBudget::for_execution(
        fsl_package::EmitLimits::fixture(),
        &bounds,
        storage,
    );
    let graph = source_owner
        .check_source_with_execution(
            declarations,
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
            &bounds,
            storage,
            false,
        )
        .expect("the false synthesis is well typed");
    let package = fsl_package::link_prepared(graph, source_owner)
        .expect("the checked synthesis retains its original source owner");
    let synthesis = package
        .checker_record()
        .syntheses()
        .first()
        .expect("the checked synthesis is present");

    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "s0"},
        "observation": "current",
        "model": {"identity": COUNTER_PACKAGE},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{
            "population": format!("ix://{COUNTER_PACKAGE}/counters"),
            "complete": true,
            "objects": [{
                "key": "c",
                "type": format!("ix://{COUNTER_PACKAGE}/Counter"),
                "fields": {"value": {"integer": "1"}}
            }]
        }]
    });
    let snapshot_bytes = snapshot.to_string().into_bytes();
    let snapshot_key = document_reference(&snapshot_bytes).expect("snapshot identity");
    let snapshots = BTreeMap::from([(snapshot_key, snapshot_bytes)]);
    let start = DocumentRef {
        authority: "test".to_owned(),
        identity: "s0".to_owned(),
    };
    let population = filament_checked::key::DeclarationKey {
        package: COUNTER_PACKAGE.to_owned(),
        node: format!("ix://{COUNTER_PACKAGE}/counters"),
    };
    let mut model = ModelSimulationRequest {
        input: ModelCheckInput::source(&package),
        packages: &packages,
        snapshots: &snapshots,
        initial: vec![start],
        universes: vec![PopulationUniverse {
            population,
            keys: vec!["c".to_owned()],
        }],
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            emit: fsl_package::EmitLimits::fixture(),
        },
    };
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    if let Some(input_bytes) = identity_bound {
        model.input = model.input.with_reference_budget(
            std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
                ctx.bounds(),
                ctx.builder(),
            )),
            IdentityLimits { input_bytes },
        );
    }
    let subject = fsl_replay::checked_subject(&model, Vec::new()).expect("checked subject");
    let system = ModelSystem::new(model, &mut ctx).expect("the checked counter subject admits");
    let initial = system
        .try_initial(&mut ctx)
        .expect("the initial state constructs")
        .into_iter()
        .next()
        .expect("one initial state");
    let state_key = system
        .state_key(
            &initial,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &ctx,
        )
        .expect("the canonical state key")
        .0;

    let budget = Budget::from_settings(&IntakeLimits::default(), &cancel);
    let selection =
        PlanCertificateSelection::Source(SourcePlanSelection::new(&package, synthesis, &[]));
    let result = check_plan_certificate(
        PlanCertificateCheckRequest {
            subject: &subject,
            selection: &selection,
            transport: PlanCertificateTransport {
                kind: CertificateKind::Closure,
                objective: CertificateObjective::General,
                merges: false,
                config: PlanCertificateCheckConfig {
                    min_length,
                    max_length,
                    max_state_key_bytes: 1 << 20,
                },
                entries: vec![PlanCertificateEntry {
                    key: CertificateNodeKey {
                        state: state_key,
                        monitors: Vec::new(),
                        depth: 0,
                        accumulated: None,
                        prefix: None,
                    },
                    state: initial,
                    scenarios: Vec::new(),
                    monitors: Vec::new(),
                    timed_cells: Vec::new(),
                    weighted_clock_cell: None,
                    parent: None,
                    value: None,
                    successors: Vec::new(),
                }],
            },
            budget,
            plan_value: None,
        },
        &mut ctx,
    );
    if let Some(bound) = identity_bound {
        use fsl_eval::temporal::TemporalRefusal;
        use fsl_foundation::diagnostic::EncodingRefusal;
        let Err(PlanCertificateCheckStop::NativeFailure(original)) = result else {
            panic!("the checker must stop before deciding closure: {result:?}");
        };
        let PlanCertificateCheckFailure::Temporal(TemporalRefusal::Encoding(
            EncodingRefusal::Limit(limit),
        )) = *original
        else {
            panic!("the original identity limit is required: {original:?}");
        };
        assert_eq!(limit.setting().name(), "identity.input_bytes");
        assert_eq!(limit.configured_bound(), bound);
        assert!(limit.actual() > u128::from(bound));
        return;
    }
    let result = result.expect("a false claim is a checker verdict");

    assert_eq!(
        result,
        PlanCertificateOutcome::Rejected {
            rule: PlanCertificateRule::Closure,
            entry: 0,
        },
        "the false infeasibility certificate omits enabled counter transitions"
    );
}
