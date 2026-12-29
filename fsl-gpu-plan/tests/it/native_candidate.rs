// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native postcondition verifier controls against the shared fsl-eval ABI.

use std::num::NonZeroUsize;
use std::sync::Arc;

use filament_exact::{Cancel, Integer, NodeKey, Value};
use fsl_bench::mc::ring;
use fsl_bench::route;
use fsl_bench::world::{World, AMPLE};
use fsl_eval::context::EvalContext;
use fsl_eval::execution::{PrepareLimits, PrepareSteps};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::{
    NativeCandidatePhase, NativeCandidatePhaseDisposition, NativeCandidatePhaseVerifier,
    NativeCandidateVerifierBinding, NativeCandidateVerifierError, NativeParentOrdinal,
    NativePostconditionIdentity, NativePreparedCandidateBatch, NativePreparedCandidateRow,
    NativeRowOrdinal,
};
use fsl_gpu_plan::{NativeCandidateGpuVerifier, NativeCandidateGpuVerifierError};
use ix_trace_rs::trace;

fn bound_model(
    postcondition: &str,
    ctx: &mut EvalContext<'_>,
) -> (World, NativeCandidateVerifierBinding, Vec<u8>) {
    let mut source = ring(1, 1, false, "");
    source
        .profiles
        .push_str("profile val = \"filament.value.complete/v1\";\n");
    source.integers[0] = ("Level".to_owned(), 5, 8);
    source.objects[0].1[0].1 = 5;
    source.operations[0]
        .parameters
        .push(("amount".to_owned(), "ix://bench/ring/Level".to_owned()));
    source.operations[0].modifies.clear();
    source.body = format!("post Step using v on M::Cell::step {{ {postcondition} }}");
    let world = World::build_with_context(&source, &fsl_cst::ParserContext::new())
        .expect("the bounded integer model and postcondition check");
    let system = ModelSystem::new(world.simulation(), ctx).expect("the model admits");
    let cancel = Cancel::new();
    let limits = PrepareLimits::default();
    let mut meter = PrepareSteps::new(&limits, &cancel);
    let native_model = system
        .native_model_ir(ctx, &mut || meter.visit_node())
        .expect("the checked model exports native IR")
        .expect("the model has a finite native profile");
    let binding = NativeCandidateVerifierBinding::from_model_layout(Arc::new(native_model), 0)
        .expect("the verifier binds the checked operation and packed layout");
    let initial = system
        .initial_states(ctx)
        .expect("the model has an admitted initial state")
        .first()
        .expect("the model's initial state is present");
    let packed = system
        .pack_state(initial, ctx)
        .expect("the initial state packs")
        .expect("the checked model has a packed state");
    let padded_bytes = packed
        .with_row_bytes(<[u8]>::to_vec)
        .expect("the owner exposes its packed state bytes");
    let state_bytes = padded_bytes[..binding.layout().logical_byte_len].to_vec();
    (world, binding, state_bytes)
}

fn prepared_batch(
    binding: &NativeCandidateVerifierBinding,
    ranks: &[u128],
    phase: NativeCandidatePhase,
    state_bytes: &[u8],
) -> NativePreparedCandidateBatch {
    let clause = &binding.operation().postconditions[0];
    let amount_parameter = clause
        .parameters
        .iter()
        .find(|parameter| parameter.name.as_deref() == Some("amount"))
        .expect("the checked clause binds the operation amount");
    let local_len = clause
        .parameters
        .iter()
        .map(|parameter| usize::try_from(parameter.slot).expect("slot fits usize") + 1)
        .max()
        .expect("the checked clause has a local parameter");
    let postcondition =
        (phase == NativeCandidatePhase::Postcondition).then_some(NativePostconditionIdentity {
            operation: 0,
            index: 0,
        });
    let rows = ranks
        .iter()
        .enumerate()
        .map(|(index, rank)| {
            let mut bound_locals = vec![0; local_len];
            bound_locals[amount_parameter.slot as usize] = *rank;
            NativePreparedCandidateRow {
                parent: NativeParentOrdinal(9),
                ordinal: NativeRowOrdinal((1_u128 << 64) + index as u128),
                operation: 0,
                receiver: 0,
                // The provider observer supplies bound locals and may omit
                // already-consumed operation parameters.
                parameters: Vec::new(),
                frame_values: Vec::new(),
                frame_value_identities: Vec::new(),
                bound_locals,
                postcondition,
                predecessor_state: state_bytes.to_vec(),
                candidate_state: Some(state_bytes.to_vec()),
            }
        })
        .collect();
    NativePreparedCandidateBatch::new(
        phase,
        NonZeroUsize::new(ranks.len().max(1)).expect("the batch limit is nonzero"),
        rows,
        ranks
            .last()
            .map(|_| NativeRowOrdinal((1_u128 << 64) + ranks.len() as u128)),
    )
    .expect("prepared native rows are bounded and ordered")
}

fn verifier(
    binding: NativeCandidateVerifierBinding,
    max_device_bytes: usize,
) -> NativeCandidateGpuVerifier {
    NativeCandidateGpuVerifier::new(
        binding,
        NonZeroUsize::new(8).expect("nonzero row ceiling"),
        max_device_bytes,
    )
}

#[test]
#[trace("FR-1070-AC-16")]
fn unsupported_phase_is_an_operational_provider_error() {
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let (_, binding, state_bytes) = bound_model("amount < 7", &mut ctx);
    let batch = prepared_batch(
        &binding,
        &[0, 1],
        NativeCandidatePhase::Precondition,
        &state_bytes,
    );
    let error = verifier(binding, usize::MAX)
        .verify(&batch)
        .expect_err("preconditions are outside the concrete CUDA subset");
    assert!(matches!(
        error,
        NativeCandidateVerifierError::Provider(NativeCandidateGpuVerifierError::UnsupportedPhase(
            NativeCandidatePhase::Precondition
        ))
    ));
}

#[test]
#[trace("FR-1070-AC-16")]
fn unsupported_expression_is_an_operational_provider_error() {
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let (_, binding, state_bytes) = bound_model("amount < 7 and amount > 5", &mut ctx);
    let batch = prepared_batch(
        &binding,
        &[0, 1],
        NativeCandidatePhase::Postcondition,
        &state_bytes,
    );
    let error = verifier(binding, usize::MAX)
        .verify(&batch)
        .expect_err("compound short-circuit clauses remain unsupported");
    assert!(matches!(
        error,
        NativeCandidateVerifierError::Provider(
            NativeCandidateGpuVerifierError::UnsupportedExpression
        )
    ));
}

#[test]
#[trace("FR-1070-AC-16")]
fn device_memory_refusal_is_an_operational_provider_error() {
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let (_, binding, state_bytes) = bound_model("amount < 7", &mut ctx);
    let batch = prepared_batch(
        &binding,
        &[1],
        NativeCandidatePhase::Postcondition,
        &state_bytes,
    );
    let error = verifier(binding, 7)
        .verify(&batch)
        .expect_err("one input and one output word need eight bytes");
    assert!(matches!(
        error,
        NativeCandidateVerifierError::Provider(NativeCandidateGpuVerifierError::Device(
            fsl_gpu::GpuError::DeviceMemoryLimit {
                needed: 8,
                limit: 7
            }
        ))
    ));
}

#[test]
#[trace("FR-1070-AC-16")]
fn rank_over_u32_is_an_operational_provider_error() {
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let (_, binding, state_bytes) = bound_model("amount < 7", &mut ctx);
    let batch = prepared_batch(
        &binding,
        &[u128::from(u32::MAX) + 1],
        NativeCandidatePhase::Postcondition,
        &state_bytes,
    );
    let error = verifier(binding, usize::MAX)
        .verify(&batch)
        .expect_err("an unrepresentable rank must be refused, not narrowed");
    assert!(matches!(
        error,
        NativeCandidateVerifierError::Provider(
            NativeCandidateGpuVerifierError::RankOutsideU32 { .. }
        )
    ));
}

#[test]
#[trace("FR-1070-AC-16")]
fn invalid_packed_padding_is_an_operational_provider_error() {
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let (_, binding, mut state_bytes) = bound_model("amount < 7", &mut ctx);
    let padding_bits = binding.layout().trailing_byte_padding_bits;
    assert!(padding_bits > 0);
    *state_bytes
        .last_mut()
        .expect("the logical row has a final byte") |= 1 << (8 - padding_bits);
    let batch = prepared_batch(
        &binding,
        &[1],
        NativeCandidatePhase::Postcondition,
        &state_bytes,
    );
    let error = verifier(binding, usize::MAX)
        .verify(&batch)
        .expect_err("nonzero packed row padding cannot reach the device");
    assert!(matches!(
        error,
        NativeCandidateVerifierError::Provider(NativeCandidateGpuVerifierError::InvalidPackedRow {
            state: "predecessor",
            ..
        })
    ));
}

#[test]
#[ignore = "requires a qualified CUDA device"]
#[trace("FR-1070-AC-16")]
fn postcondition_gpu_results_match_cpu_reference_in_global_row_order() {
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let (world, binding, state_bytes) = bound_model("amount < 7", &mut ctx);
    let ranks = [1_u128, 2, 0, 3];
    let batch = prepared_batch(
        &binding,
        &ranks,
        NativeCandidatePhase::Postcondition,
        &state_bytes,
    );
    assert!(binding.operation().postconditions[0]
        .nodes
        .iter()
        .any(|node| matches!(
            (&node.expression, &node.domain),
            (
                fsl_eval::simulation::NativeExpression::Literal(
                    fsl_eval::simulation::NativeLiteral::Integer(0)
                ),
                fsl_eval::simulation::NativeValueDomain::Integer { lower, upper, .. }
            ) if lower == "7" && upper == "7"
        )));
    let system = ModelSystem::new(world.simulation(), &mut ctx).expect("the model admits");
    let state = system
        .initial_states(&ctx)
        .expect("the model has an admitted initial state")[0]
        .clone();
    let object_type = system
        .type_identity(&world.key("Cell"))
        .expect("the checked Cell type is available");
    let selected_clause = binding.operation().postconditions[0].identity.clone();
    let cases = system
        .operation_cases(
            &state,
            object_type.clone(),
            "step",
            object_type,
            &|identity: NodeKey| identity == selected_clause,
            &mut ctx,
        )
        .expect("the checked CPU operation evaluates the selected clause");
    assert_eq!(cases.enabled, 4);
    assert!(cases.undecided.is_empty());
    assert_eq!(cases.steps.len(), 2);
    let cpu = ranks.map(|rank| {
        let argument = Integer::from(5 + rank as i64);
        cases
            .steps
            .iter()
            .any(|step| {
                matches!(step.arguments.first(), Some(Value::Integer(actual)) if actual == &argument)
            })
    });
    let reply = verifier(binding, 1024)
        .verify(&batch)
        .expect("the qualified CUDA provider verifies the page");
    batch
        .validate_reply(&reply)
        .expect("the verifier returns every row in exact ordinal order");
    let actual: Vec<_> = reply
        .outcomes
        .iter()
        .map(|outcome| outcome.disposition == NativeCandidatePhaseDisposition::Accepted)
        .collect();
    assert_eq!(actual, cpu);
    assert_eq!(
        reply
            .outcomes
            .iter()
            .map(|outcome| outcome.ordinal)
            .collect::<Vec<_>>(),
        batch
            .rows()
            .iter()
            .map(|row| row.ordinal)
            .collect::<Vec<_>>()
    );
    assert_eq!(
        reply.outcomes[1].disposition,
        NativeCandidatePhaseDisposition::Rejected
    );
}
