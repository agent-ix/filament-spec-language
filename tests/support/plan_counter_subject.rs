// SPDX-License-Identifier: AGPL-3.0-or-later
//! A checked counter subject and its one-step closure transport for checker tests.

#![allow(
    dead_code,
    reason = "each checker test target uses the fixture parts it needs"
)]

use std::collections::BTreeMap;

use filament_exact::{Bounds, Rational, StorageBudget, StorageClass};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimState, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_foundation::SourceIdentity;
use fsl_replay_base::plan_certificate_transport::{
    CertificateKind, CertificateNodeKey, CertificateObjective, CertificateStep,
    PlanCertificateCheckConfig, PlanCertificateEntry, PlanCertificateTransport,
};
use fsl_replay_base::test_support::prelude::*;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;
use fsl_semantics::model::observation::{document_reference, DocumentRef, ObservationLimits};
use serde_json::json;

fn test_ctx(bounds: &Bounds) -> EvalContext<'_> {
    fsl_replay_spine::route::route_ctx(bounds, filament_eval::StorageLimits::default())
}

pub(crate) fn with_counter_subject(
    contract: &str,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    profiles: &str,
    second_model: bool,
    test: impl FnOnce(&ModelSimulationRequest<'_>, &ModelSystem<'_>, ModelSimState),
) {
    let fixture = FixtureContext::new();
    let bounds = fixture.bounds();
    let storage = StorageBudget::new(StorageClass::Builder, 64 * 1024 * 1024);
    let domain = filament_specification::published_file(
        "proposals/planning-v1/fixtures/counter/model.semantic-ir.json",
    )
    .expect("FSpec publishes the planning counter model");
    let other = second_model.then(|| {
        std::str::from_utf8(domain)
            .unwrap()
            .replace("example/plan-counter", "example/other-counter")
    });
    let packages = fsl_model_intake::package_input(
        std::iter::once(domain).chain(other.as_deref().map(str::as_bytes)),
        bounds,
        &storage,
    )
    .expect("the model packages admit");
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         {profiles}model M = \"example/plan-counter\";\n\
         function q using v(x: Integer): Integer pure {{ 6 mod x }}\n{contract}"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("agent-ix", "qsl4411-checker"),
        "qsl4411-checker.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the unit parses");
    assert!(
        parsed.is_admissible(),
        "diagnostics: {:?}",
        parsed.diagnostics()
    );
    let built = fsl_forms::build_unit(&parsed).expect("the unit forms build");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        bounds,
        &storage,
    )
    .expect("the model selection admits")
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_form(
            &fsl_cst::ParserContext::new(),
            text,
            fsl_cst::SyntaxLimits::default(),
            bounds.cancel(),
        )
    })
    .expect("the operation clauses parse");
    let declarations = fsl_semantics::check::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "qsl4411-checker".to_owned(),
        built,
        models,
        Vec::new(),
        bounds,
        &storage,
    )
    .expect("the unit assembles");
    let graph = declarations
        .check(
            CheckMode::Kernel,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("the unit checks");
    let package = fsl_package_base::CheckedPackage::link(graph);
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "s0"},
        "observation": "current",
        "model": {"identity": "example/plan-counter"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{
            "population": "ix://example/plan-counter/counters",
            "complete": true,
            "objects": [{
                "key": "c",
                "type": "ix://example/plan-counter/Counter",
                "fields": {"value": {"integer": "1"}}
            }]
        }]
    })
    .to_string()
    .into_bytes();
    let reference = document_reference(&snapshot).expect("snapshot reference");
    let snapshots = BTreeMap::from([(reference, snapshot)]);
    let request = ModelSimulationRequest {
        input: fsl_eval::simulation::model::ModelCheckInput::source(&package),
        packages: &packages,
        snapshots: &snapshots,
        initial: vec![DocumentRef {
            authority: "test".to_owned(),
            identity: "s0".to_owned(),
        }],
        universes: vec![PopulationUniverse {
            population: filament_checked::key::DeclarationKey {
                package: "example/plan-counter".to_owned(),
                node: "ix://example/plan-counter/counters".to_owned(),
            },
            keys: vec!["c".to_owned()],
        }],
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            emit: fsl_package_base::EmitLimits::fixture(),
        },
    };
    let mut ctx = test_ctx(bounds);
    let system = if second_model {
        ModelSystem::over_model(request.clone(), "example/plan-counter", &mut ctx)
    } else {
        ModelSystem::new(request.clone(), &mut ctx)
    }
    .expect("the model system admits")
    .with_identity_limits(identity);
    let initial = system
        .initial_states(&ctx)
        .expect("the initial states construct")
        .first()
        .cloned()
        .expect("one initial state");
    test(&request, &system, initial);
}

pub(crate) fn entry(
    system: &ModelSystem<'_>,
    state: ModelSimState,
    depth: u64,
    parent: Option<(usize, CertificateStep)>,
) -> PlanCertificateEntry {
    let fixture = FixtureContext::new();
    let bounds = fixture.bounds();
    let ctx = test_ctx(bounds);
    let key = system
        .state_key(
            &state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &ctx,
        )
        .expect("the state key constructs")
        .0;
    PlanCertificateEntry {
        key: CertificateNodeKey {
            state: key,
            monitors: vec![],
            depth,
            accumulated: None,
            prefix: None,
        },
        state,
        scenarios: vec![],
        monitors: vec![],
        timed_cells: vec![],
        weighted_clock_cell: None,
        parent,
        value: None,
        successors: vec![],
    }
}

pub(crate) fn transport(entries: Vec<PlanCertificateEntry>) -> PlanCertificateTransport {
    PlanCertificateTransport {
        kind: CertificateKind::Closure,
        objective: CertificateObjective::General,
        merges: false,
        config: PlanCertificateCheckConfig {
            min_length: 0,
            max_length: 1,
            max_state_key_bytes: 1 << 20,
            max_check_work: 1 << 20,
        },
        entries,
    }
}

pub(crate) fn one_steps(
    system: &ModelSystem<'_>,
    initial: &ModelSimState,
) -> Vec<(CertificateStep, ModelSimState)> {
    use fsl_eval::simulation::model::{
        NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };

    let operations = increment_operations(system);
    let mut found = Vec::new();
    let fixture = FixtureContext::new();
    let bounds = fixture.bounds();
    let storage = StorageBudget::new(StorageClass::Builder, 64 * 1024 * 1024);
    let mut ctx = test_ctx(bounds);
    system
        .visit_plan_candidates(
            initial,
            &operations,
            &mut |event| {
                if let Event::Completed {
                    transition,
                    receiver,
                    arguments,
                    state,
                    outcome,
                } = event
                {
                    found.push((
                        CertificateStep {
                            invocation: transition.clone(),
                            outcome_ordinal: outcome,
                            delay: Rational::from_parts(
                                &filament_exact::Integer::zero(),
                                &filament_exact::Integer::one(),
                                bounds,
                                &storage,
                            )
                            .expect("zero delay fits the route bounds"),
                            objective_bound: None,
                            native: Some(std::sync::Arc::new((
                                receiver.clone(),
                                arguments
                                    .iter()
                                    .map(|value| {
                                        value
                                            .checked_copy(bounds, &storage)
                                            .expect("native arguments fit the route bounds")
                                    })
                                    .collect(),
                            ))),
                            scheduled: None,
                        },
                        state.clone(),
                    ));
                    Control::Continue
                } else {
                    Control::Continue
                }
            },
            &mut ctx,
        )
        .expect("the counter transition expands");
    assert!(!found.is_empty(), "inc has an enabled transition");
    found
}

pub(crate) fn two_entry_transport(
    system: &ModelSystem<'_>,
    initial: ModelSimState,
) -> PlanCertificateTransport {
    let steps = one_steps(system, &initial);
    let parent_steps = one_steps(system, &initial)
        .into_iter()
        .map(|(step, _)| step)
        .collect::<Vec<_>>();
    let root = entry(system, initial, 0, None);
    let mut entries = vec![root];
    for ((root_step, successor), parent_step) in steps.into_iter().zip(parent_steps) {
        let target = entries.len();
        entries[0].successors.push((root_step, target));
        entries.push(entry(system, successor, 1, Some((0, parent_step))));
    }
    transport(entries)
}

pub(crate) fn increment_operations(
    system: &ModelSystem<'_>,
) -> Vec<(filament_exact::EffectiveId, String)> {
    system
        .operations()
        .iter()
        .filter(|(_, name, _)| *name == "inc")
        .map(|(declaring, name, _)| (declaring.clone(), (*name).to_owned()))
        .collect::<Vec<_>>()
}
