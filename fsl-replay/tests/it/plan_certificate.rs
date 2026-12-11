// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 R-64: the replay-side plan checker rejects a false infeasibility
//! certificate over a checked synthesis.

use std::collections::BTreeMap;

use filament_exact::{Cancel, ScalarLimits};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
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
    check_plan_certificate, PlanCertificateBinding, PlanCertificateCheckRequest,
    PlanCertificateOutcome, PlanCertificateRule,
};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{document_reference, DocumentRef, ObservationLimits};
use ix_trace_rs::trace;
use serde_json::json;

const COUNTER_PACKAGE: &str = "example/plan-counter";

#[trace("FR-1051-AC-16")]
#[test]
fn r64_the_plan_checker_rejects_a_false_infeasibility_certificate() {
    let document = filament_specification::published_file(
        "proposals/planning-v1/fixtures/counter/model.semantic-ir.json",
    )
    .expect("FSpec publishes the planning counter model")
    .to_vec();
    let packages = fsl_model_intake::package_input([document.as_slice()])
        .expect("the counter model package admits");
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        model M = \"example/plan-counter\";\n\
        type Lengths = Int[0, 1];\n\
        synthesis Reach using v grammar M::Counter domain Lengths satisfies { false };\n";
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
    )
    .expect("the model selection admits")
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_text(
            &fsl_cst::ParserContext::new(),
            text,
            fsl_cst::SyntaxLimits::default(),
        )
    })
    .expect("the operation clauses parse");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "qsl4491-plan-certificate".to_owned(),
        built,
        models,
        Vec::new(),
    )
    .expect("the synthesis package assembles");
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("the false synthesis is well typed");
    let package = fsl_package::CheckedPackage::link(graph);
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
    let limits = ScalarLimits {
        integer_bits: 1 << 20,
        decimal_digits: 1 << 20,
        scale_expansion: 1 << 20,
        text_input_bytes: 1 << 20,
        text_scalars: 1 << 20,
        normalized_scalars: 1 << 20,
        unit_edges: 1 << 20,
        value_occurrences: 1 << 20,
        work_units: 1 << 30,
        result_units: 1 << 30,
        projection_bytes: 1 << 30,
    };
    let binding = PlanCertificateBinding {
        packages: &packages,
        normalization: ModelNormalizationLimits::default(),
        snapshots: &snapshots,
        initial: vec![start.clone()],
        universes: vec![PopulationUniverse {
            population: population.clone(),
            keys: vec!["c".to_owned()],
        }],
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        observation: ObservationLimits::default(),
        emit: fsl_package::EmitLimits::fixture(),
    };
    let system = ModelSystem::new(ModelSimulationRequest {
        input: ModelCheckInput::source(&package),
        packages: &packages,
        normalization: ModelNormalizationLimits::default(),
        snapshots: &snapshots,
        initial: vec![start],
        universes: vec![PopulationUniverse {
            population,
            keys: vec!["c".to_owned()],
        }],
        observation: ObservationLimits::default(),
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        meter: limits,
        emit: fsl_package::EmitLimits::fixture(),
    })
    .expect("the checked counter subject admits");
    let initial = system
        .try_initial()
        .expect("the initial state constructs")
        .into_iter()
        .next()
        .expect("one initial state");
    let state_key = system
        .state_key(
            &initial,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .expect("the canonical state key")
        .0;

    let cancel = Cancel::new();
    let budget = Budget::from_settings(&IntakeLimits::default(), limits, &cancel);
    let result = check_plan_certificate(PlanCertificateCheckRequest {
        package: &package,
        synthesis,
        binding: &binding,
        policies: Vec::new(),
        scalar_limits: limits,
        transport: PlanCertificateTransport {
            kind: CertificateKind::Closure,
            objective: CertificateObjective::General,
            merges: false,
            config: PlanCertificateCheckConfig {
                min_length: 0,
                max_length: 1,
                max_state_key_bytes: 1 << 20,
                max_check_work: 1 << 20,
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
                parent: None,
                value: None,
                successors: Vec::new(),
            }],
        },
        budget,
        cancel: &cancel,
        plan_value: None,
    })
    .expect("a false claim is a checker verdict");

    assert_eq!(
        result,
        PlanCertificateOutcome::Rejected {
            rule: PlanCertificateRule::Closure,
            entry: 0,
        },
        "the false infeasibility certificate omits enabled counter transitions"
    );
}
