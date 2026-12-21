// SPDX-License-Identifier: AGPL-3.0-or-later
//! Generated frame facts require the same genuine source authority as clauses.

use super::*;
use fsl_eval::simulation::model::{ModelBasedTestInput, ModelCheckInput};
use std::cell::Cell;

#[derive(Default)]
struct CountAdmission(Cell<u64>);

impl RootAdmission for CountAdmission {
    fn parameter(
        &self,
        ty: &filament_exact::ValueType,
        value: &Value,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<bool, filament_exact::Stop> {
        self.0.set(self.0.get() + 1);
        NativeAdmission.parameter(ty, value, bounds, storage)
    }

    fn value(
        &self,
        ty: &filament_exact::ValueType,
        value: &Value,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<bool, filament_exact::Stop> {
        self.0.set(self.0.get() + 1);
        NativeAdmission.value(ty, value, bounds, storage)
    }
}

fn request<'a>(
    world: &'a World,
    initial: &DocumentRef,
    clause: filament_exact::NodeKey,
) -> ModelBasedTestRequest<'a> {
    ModelBasedTestRequest {
        clause: Some(clause),
        profile: sampler(),
        seed: 7,
        max_cases: 1,
        max_trace_length: Some(1),
        max_steps: u64::MAX,
        max_value_bits: None,
        subject: Some(ModelBasedTestSubject {
            packages: &world.packages,
            snapshots: &world.snapshots,
            initial: vec![initial.clone()],
            universes: universe(&["c1"]),
        }),
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        normalization: ModelNormalizationLimits::default(),
        observation: ObservationLimits::default(),
        emit: fsl_package::EmitLimits::fixture(),
        exploration: ExplorationLimits::default(),
        position_limit: 10_000,
    }
}

#[trace("FR-752-AC-24", "FR-752-AC-23")]
#[test]
fn generated_frame_selections_authenticate_owned_source_flags_before_caseless_use() {
    let mut world = kernel_counter_world(
        "pre CanInc using v on M::Counter::inc { self.value < 2 }\n\
         post Inc using v on M::Counter::inc { self.value = pre(self.value) + 1 }\n\
         invariant Safe using v on M::Counter at current { self.value >= 0 }",
    );
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let frame = world
        .package
        .checked()
        .operation_frames()
        .iter()
        .find(|frame| frame.operation().declaration().name() == "inc")
        .expect("the real checked operation retains its generated frame");
    let frame_node = frame.frame();
    assert_ne!(frame_node, frame.anchor());
    assert_eq!(frame.frame_origin().role().as_str(), "generated");
    let genuine = ModelCheckInput::source(&world.package);
    let canonical = genuine
        .state_clauses
        .iter()
        .find(|row| row.name == "Safe")
        .expect("the canonical source input retains its genuine authored invariant")
        .clone();
    assert!(canonical.invariant);
    let frame_request = request(&world, &initial, frame_node.clone());
    let admission = CountAdmission::default();
    let intact = fsl_eval::simulation::model::run_model_based_test(
        ModelBasedTestInput::Source(Box::new(genuine.clone())),
        &frame_request,
        &admission,
        &mut route::root(&route::bounds()),
    )
    .expect("the genuine frame retains its ordinary caseless contract settlement");
    assert_eq!(intact.clause_node, Some(frame_node.clone()));
    assert_eq!(intact.evidence, ModelBasedTestEvidence::Unsupported);
    assert_eq!(
        intact.cause,
        Some(ModelBasedTestCause::NoContractLevelReading)
    );
    assert_eq!(intact.counts.generated, 0);
    assert_eq!(admission.0.get(), 0);
    let invariant_node = world
        .package
        .checked()
        .state_clause("Safe")
        .expect("another actual claim can generate and test cases")
        .identity()
        .clone();
    let invariant_request = request(&world, &initial, invariant_node);
    let intact_invariant = fsl_eval::simulation::model::run_model_based_test(
        ModelBasedTestInput::Source(Box::new(genuine.clone())),
        &invariant_request,
        &NativeAdmission,
        &mut route::root(&route::bounds()),
    )
    .expect("the intact ordinary claim still reaches the genuine generator");
    assert_eq!(intact_invariant.evidence, ModelBasedTestEvidence::Tested);
    assert_eq!(intact_invariant.counts.generated, 1);

    for selected in [&frame_request, &invariant_request] {
        let mut changed = genuine.clone();
        let row = changed
            .state_clauses
            .iter_mut()
            .find(|row| row.identity == canonical.identity && row.claim == canonical.claim)
            .expect("mutate an actual owned canonical row without adding a generated projection");
        row.invariant = false;
        assert_eq!(row.identity, canonical.identity);
        assert_eq!(row.claim, canonical.claim);
        assert_eq!(row.context, canonical.context);
        assert!(std::ptr::eq(changed.source.unwrap(), &world.package));
        assert!(std::ptr::eq(changed.evaluator, genuine.evaluator));
        assert!(std::ptr::eq(changed.types, genuine.types));
        assert!(changed.reference_source_owner().is_some());
        let admission = CountAdmission::default();
        let refusal = fsl_eval::simulation::model::run_model_based_test(
            ModelBasedTestInput::Source(Box::new(changed)),
            selected,
            &admission,
            &mut route::root(&route::bounds()),
        )
        .map_err(expect_model_request_refusal)
        .expect_err("altered owned facts refuse before the frame shortcut or invariant generation");
        assert_eq!(
            (refusal.member, refusal.code, refusal.cause),
            ("package", "invalid_model_binding", "malformed-declaration"),
        );
        assert_eq!(
            admission.0.get(),
            0,
            "source authority refuses before root admission"
        );
    }
}
