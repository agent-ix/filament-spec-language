// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine bounded SC state from the established protocol-over model fixture.
use std::collections::BTreeMap;

use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::model_subject::{ModelInstance, ModelSubject, ProtocolSubject, RoleBinding};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_eval::simulation::protocol::{ProtocolSystem, ResolvedMemory, Sc};
use fsl_package_base::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;
use fsl_semantics::model::observation::{document_reference, DocumentRef, ObservationLimits};
use serde_json::json;

#[path = "../../../../fsl-semantics/tests/support/tc1070.rs"]
#[allow(
    dead_code,
    clippy::duplicate_mod,
    reason = "the shared TC-1070 model fixture is used by sibling integration tests"
)]
mod tc1070;

const SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile p = "filament.protocol.finite-global/v1";
model M = "test/orders";
protocol Flow using p over (view: M::Node) on origin {
  role Service on M::Node;
  run sequence Main {
    repeat Poll by Service visible (ready.ready) max 2 while { ready.ready }
      sequence Body { event Ready by Service as (ready: M::Flag) { true }; }
    exhausted sequence Done { }
  }
  finish End as (outcome: Boolean) { true };
}
"#;

struct Fixture {
    package: CheckedPackage,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    initial: DocumentRef,
}

fn fixture() -> Fixture {
    fixture_of(
        SOURCE,
        &tc1070::document(),
        json!({"total": {"integer": "5"}}),
    )
}

#[cfg(test)]
fn fixture_of(source: &str, document: &serde_json::Value, fields: serde_json::Value) -> Fixture {
    let root = crate::exec_fixture::Root::new();
    let ctx = root.ctx();
    let domain = serde_json::to_vec(document).expect("domain fixture serializes");
    let packages =
        fsl_model_intake::package_input([domain.as_slice()], ctx.bounds(), ctx.builder())
            .expect("domain package admitted");
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("qsl-2220", "unit.native"),
        "unit.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("unit parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("unit forms built");
    let models = admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        ctx.bounds(),
        ctx.builder(),
    )
    .expect("domain model selected");
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "qsl-2220".to_owned(),
        unit,
        models,
        Vec::new(),
        ctx.bounds(),
        ctx.builder(),
    )
    .expect("unit assembled");
    declarations
        .profile_selections
        .retain(|selection| selection.selection.alias != "p");
    declarations.protocol_profile = None;
    let package = CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("protocol checks: {refusals:?}")),
    );

    let bytes = serde_json::to_vec(&json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "qsl-2220-repeat"},
        "observation": "current",
        "model": {"identity": tc1070::model::PACKAGE},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{
            "population": tc1070::model::id("nodes"),
            "complete": true,
            "objects": [{
                "key": "node-1",
                "type": tc1070::model::id("Node"),
                "fields": fields
            }]
        }]
    }))
    .expect("snapshot serializes");
    let snapshot_identity = document_reference(&bytes).expect("snapshot identity");
    let initial = DocumentRef {
        authority: "test".to_owned(),
        identity: "qsl-2220-repeat".to_owned(),
    };
    Fixture {
        package,
        packages,
        snapshots: BTreeMap::from([(snapshot_identity, bytes)]),
        initial,
    }
}

fn simulation(fixture: &Fixture) -> (ModelSimulationRequest<'_>, ModelInstance) {
    let population = filament_checked::key::DeclarationKey {
        package: tc1070::model::PACKAGE.to_owned(),
        node: tc1070::model::id("nodes"),
    };
    let request = ModelSimulationRequest {
        input: fsl_eval::simulation::model::ModelCheckInput::source(&fixture.package),
        packages: &fixture.packages,
        snapshots: &fixture.snapshots,
        initial: vec![fixture.initial.clone()],
        universes: vec![PopulationUniverse {
            population: population.clone(),
            keys: vec!["node-1".to_owned()],
        }],
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 100_000,
            },
            emit: fsl_package_base::EmitLimits::fixture(),
        },
    };
    let over = ModelInstance {
        population,
        key: "node-1".to_owned(),
    };
    (request, over)
}

fn system(fixture: &Fixture) -> ProtocolSystem<'_, Sc> {
    let (request, over) = simulation(fixture);
    let root = crate::exec_fixture::Root::new();
    let mut ctx = root.ctx();
    let model = ModelSystem::new(request.clone(), &mut ctx).expect("model subject built");
    let protocol = fixture
        .package
        .checked()
        .protocol("Flow")
        .expect("protocol");
    let subject = ProtocolSubject {
        model: ModelSubject {
            simulation: request,
            proof_bounds: Vec::new(),
        },
        protocol: "Flow".to_owned(),
        over,
        roles: vec![RoleBinding {
            role: "Service".to_owned(),
            model: tc1070::model::PACKAGE.to_owned(),
        }],
        capacities: Vec::new(),
        memory: ResolvedMemory::resolve(protocol, &[]).expect("SC memory selected"),
    };
    ProtocolSystem::new(model, &subject, Sc, &mut ctx).expect("protocol subject built")
}

pub(super) fn candidate() -> super::ProtocolCandidate {
    use fsl_eval::simulation::{InitialStream, TransitionSystem};
    let fixture = fixture();
    let system = system(&fixture);
    let root = crate::exec_fixture::Root::new();
    let mut ctx = root.ctx();
    let mut initial = system.initial_iter();
    let state = initial
        .next_with(&mut ctx)
        .expect("an initial state")
        .expect("initial admission");
    super::ProtocolCandidate::Sc(state)
}

/// Every transition the fixture's system reaches, each once by its canonical
/// key, with the system's fairness set.
pub(super) fn reached_transitions() -> (
    Vec<fsl_eval::simulation::protocol::ProtocolTransition>,
    Vec<fsl_eval::simulation::protocol::ProtocolFairness>,
    Vec<Vec<u8>>,
) {
    use fsl_eval::simulation::{InitialStream, SubjectSystem, TransitionSystem};
    let fixture = fixture();
    let system = system(&fixture);
    let root = crate::exec_fixture::Root::new();
    let mut ctx = root.ctx();
    let mut initial = system.initial_iter();
    let mut states: Vec<_> = std::iter::from_fn(|| initial.next_with(&mut ctx))
        .map(|state| state.expect("initial admission"))
        .collect();
    let mut known = std::collections::BTreeSet::new();
    let mut transitions = Vec::new();
    let mut keys = Vec::new();
    let mut at = 0;
    while at < states.len() && at < 64 {
        let successors = system
            .successors(&states[at], &mut ctx)
            .expect("expands")
            .successors;
        for (transition, next) in successors {
            let key = system.transition_key(&transition).expect("a key");
            if known.insert(key.clone()) {
                keys.push(key);
                transitions.push(transition);
            }
            states.push(next);
        }
        at += 1;
    }
    let set = system.fairness_set(&[]).expect("the set builds");
    (transitions, set, keys)
}
