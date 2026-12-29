// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native postcondition verifier controls against the shared fsl-eval ABI.

use std::num::NonZeroUsize;
use std::sync::Arc;

use filament_exact::{Cancel, CancelCause, Integer, NodeKey, Value};
use fsl_bench::mc::ring;
use fsl_bench::route;
use fsl_bench::world::{World, AMPLE};
use fsl_eval::context::EvalContext;
use fsl_eval::execution::{PrepareFailure, PrepareLimits, PrepareSteps};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::{
    NativeCandidatePhase, NativeCandidatePhaseDisposition, NativeCandidatePhaseObserver,
    NativeCandidatePhaseVerifier, NativeCandidateVerifierBinding, NativeCandidateVerifierError,
    NativeExpression, NativeKernelProviderFailure, NativeParentOrdinal,
    NativePostconditionIdentity, NativePreparedCandidateBatch, NativePreparedCandidateRow,
    NativeRowOrdinal,
};
use fsl_gpu::U32_BLOCK_THREADS;
use fsl_gpu_plan::{NativeCandidateGpuVerifier, NativeCandidateGpuVerifierError};
use ix_trace_rs::trace;

fn bound_model(
    postcondition: &str,
    lower: i64,
    upper: i64,
    ctx: &mut EvalContext<'_>,
) -> (World, NativeCandidateVerifierBinding, Vec<u8>) {
    let mut source = ring(1, 1, false, "");
    source
        .profiles
        .push_str("profile val = \"filament.value.complete/v1\";\n");
    source.integers[0] = ("Level".to_owned(), lower, upper);
    source.objects[0].1[0].1 = lower;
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
    let binding = NativeCandidateVerifierBinding::from_model_layout_metered(
        Arc::new(native_model),
        0,
        &mut || meter.visit_node(),
        &mut |_| Ok::<(), PrepareFailure>(()),
    )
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
    receiver: u32,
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
                receiver,
                // The provider observer supplies bound locals and may omit
                // already-consumed operation parameters.
                parameters: Vec::new(),
                frame_values: Vec::new(),
                frame_value_identities: Vec::new(),
                bound_locals,
                precondition: None,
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
    verifier_with_limits(
        binding,
        NonZeroUsize::new(8).expect("nonzero row ceiling"),
        max_device_bytes,
        Cancel::new(),
    )
}

fn verifier_with_limits(
    binding: NativeCandidateVerifierBinding,
    max_rows: NonZeroUsize,
    max_device_bytes: usize,
    cancel: Cancel,
) -> NativeCandidateGpuVerifier {
    NativeCandidateGpuVerifier::new(binding, max_rows, max_device_bytes, cancel)
}

#[test]
#[trace("FR-1070-AC-16")]
fn unsupported_phase_is_an_operational_provider_error() {
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let (_, binding, state_bytes) = bound_model("amount < 7", 5, 8, &mut ctx);
    let batch = prepared_batch(
        &binding,
        &[0, 1],
        NativeCandidatePhase::Invariant,
        &state_bytes,
        0,
    );
    let error = verifier(binding, usize::MAX)
        .verify(&batch)
        .expect_err("preconditions are outside the concrete CUDA subset");
    assert!(matches!(
        error,
        NativeCandidateVerifierError::Provider(NativeCandidateGpuVerifierError::UnsupportedPhase(
            NativeCandidatePhase::Invariant
        ))
    ));
}

#[test]
#[trace("FR-1070-AC-16")]
fn observer_skips_unselected_operation_and_unsupported_phase() {
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let (_, binding, _) = bound_model("amount < 7", 5, 8, &mut ctx);
    let observer = verifier(binding, usize::MAX);
    assert!(!NativeCandidatePhaseObserver::observes(
        &observer,
        0,
        NativeCandidatePhase::Precondition
    ));
    assert!(!NativeCandidatePhaseObserver::observes(
        &observer,
        1,
        NativeCandidatePhase::Postcondition
    ));
    assert!(NativeCandidatePhaseObserver::observes(
        &observer,
        0,
        NativeCandidatePhase::Postcondition
    ));

    let mut compound_ctx = route::root(&bounds);
    let (_, compound_binding, _) =
        bound_model("amount < 7 and amount > 5", 5, 8, &mut compound_ctx);
    let compound_observer = verifier(compound_binding, usize::MAX);
    assert!(!NativeCandidatePhaseObserver::observes(
        &compound_observer,
        0,
        NativeCandidatePhase::Postcondition
    ));
}

#[test]
#[trace("FR-1070-AC-16")]
fn observer_skips_entire_operation_with_mixed_supported_and_unsupported_postconditions() {
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let (_, binding, _) = bound_model("amount < 7", 5, 8, &mut ctx);
    let mut model = binding.model().clone();
    let operation = &mut model.operations[0];
    let mut unsupported = operation.postconditions[0].clone();
    let root = unsupported.root;
    let NativeExpression::Less(left, right) = &unsupported.nodes[root].expression else {
        panic!("fixture has a direct less-than root");
    };
    unsupported.nodes[root].expression = NativeExpression::And(*left, *right);
    unsupported.name.push_str("_unsupported");
    operation.postconditions.push(unsupported);
    let mixed_binding = NativeCandidateVerifierBinding::from_model_layout_metered(
        Arc::new(model),
        0,
        &mut || Ok::<(), std::convert::Infallible>(()),
        &mut |_| Ok::<(), std::convert::Infallible>(()),
    )
    .expect("the synthetic checked row retains the exact packed layout");
    let observer = verifier(mixed_binding, usize::MAX);
    assert!(
        !NativeCandidatePhaseObserver::observes(&observer, 0, NativeCandidatePhase::Postcondition),
        "the whole phase falls back to CPU when any clause is unsupported"
    );
}

#[test]
#[trace("FR-1070-AC-16")]
fn packed_projection_meter_stop_is_preserved_before_projection() {
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let (_, binding, _) = bound_model("amount < 7", 5, 8, &mut ctx);
    let model = Arc::new(binding.model().clone());
    let mut visits = 0;
    let result = NativeCandidateVerifierBinding::from_model_layout_metered(
        model,
        0,
        &mut || {
            visits += 1;
            Err(visits)
        },
        &mut |_| Ok::<(), usize>(()),
    );
    assert!(matches!(
        result,
        Err(fsl_eval::simulation::NativeCandidateBindingProjectionError::Meter(1))
    ));
    assert_eq!(visits, 1);
}

#[test]
#[trace("FR-1070-AC-16")]
fn packed_projection_retained_bytes_are_charged_before_projection() {
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let (_, binding, _) = bound_model("amount < 7", 5, 8, &mut ctx);
    let model = Arc::new(binding.model().clone());
    let mut requested_bytes = 0;
    let result = NativeCandidateVerifierBinding::from_model_layout_metered(
        model,
        0,
        &mut || Ok::<(), &'static str>(()),
        &mut |bytes| {
            requested_bytes = bytes;
            Err("layout byte limit")
        },
    );
    assert!(matches!(
        result,
        Err(
            fsl_eval::simulation::NativeCandidateBindingProjectionError::Meter("layout byte limit")
        )
    ));
    assert!(requested_bytes > 0, "the full output byte bound is charged");
}

#[test]
#[trace("FR-1070-AC-16")]
fn unsupported_expression_is_an_operational_provider_error() {
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let (_, binding, state_bytes) = bound_model("amount < 7 and amount > 5", 5, 8, &mut ctx);
    let batch = prepared_batch(
        &binding,
        &[0, 1],
        NativeCandidatePhase::Postcondition,
        &state_bytes,
        0,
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
    let (_, binding, state_bytes) = bound_model("amount < 7", 5, 8, &mut ctx);
    let batch = prepared_batch(
        &binding,
        &[1],
        NativeCandidatePhase::Postcondition,
        &state_bytes,
        u32::MAX,
    );
    let error = verifier(binding.clone(), 7)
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

    let mut observer = verifier(binding, 7);
    assert!(matches!(
        NativeCandidatePhaseObserver::verify(&mut observer, &batch),
        Err(NativeKernelProviderFailure::Backend)
    ));
}

#[test]
#[trace("FR-1070-AC-16")]
fn row_limit_precedes_deep_binding_validation() {
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let (_, binding, state_bytes) = bound_model("amount < 7", 5, 8, &mut ctx);
    let batch = prepared_batch(
        &binding,
        &[0, 1],
        NativeCandidatePhase::Postcondition,
        &state_bytes,
        u32::MAX,
    );
    let error = verifier_with_limits(
        binding,
        NonZeroUsize::new(1).expect("nonzero row limit"),
        usize::MAX,
        Cancel::new(),
    )
    .verify(&batch)
    .expect_err("the row cap is checked before deep row validation");
    assert!(matches!(
        error,
        NativeCandidateVerifierError::Provider(NativeCandidateGpuVerifierError::RowLimit)
    ));
}

#[test]
#[trace("FR-1070-AC-16")]
fn original_cancellation_authority_reaches_provider_preflight() {
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let (_, binding, state_bytes) = bound_model("amount < 7", 5, 8, &mut ctx);
    let batch = prepared_batch(
        &binding,
        &[1],
        NativeCandidatePhase::Postcondition,
        &state_bytes,
        0,
    );
    let cancel = Cancel::new();
    let verifier = verifier_with_limits(
        binding,
        NonZeroUsize::new(8).expect("nonzero row limit"),
        usize::MAX,
        cancel.clone(),
    );
    cancel.cancel(CancelCause::Requested);
    let error = verifier
        .verify(&batch)
        .expect_err("the provider polls the caller's cancellation authority");
    assert!(matches!(
        error,
        NativeCandidateVerifierError::Provider(NativeCandidateGpuVerifierError::Device(
            fsl_gpu::GpuError::Cancelled(CancelCause::Requested)
        ))
    ));
}

#[test]
#[trace("FR-1070-AC-16")]
fn rank_over_u32_is_an_operational_provider_error() {
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let (_, binding, state_bytes) = bound_model("amount < 7", 5, 8, &mut ctx);
    let batch = prepared_batch(
        &binding,
        &[u128::from(u32::MAX) + 1],
        NativeCandidatePhase::Postcondition,
        &state_bytes,
        0,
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
    let (_, binding, mut state_bytes) = bound_model("amount < 7", 5, 8, &mut ctx);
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
        0,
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
    let cross_block_ranks = |radix: u32,
                             first_block_lane_zero: u32,
                             first_block_lane_one: u32,
                             block_two_lane_zero: u32,
                             block_two_lane_one: u32| {
        (0..=U32_BLOCK_THREADS + 1)
            .map(|rank| {
                u128::from(if rank == U32_BLOCK_THREADS {
                    block_two_lane_zero
                } else if rank == U32_BLOCK_THREADS + 1 {
                    block_two_lane_one
                } else if rank == 0 {
                    first_block_lane_zero
                } else if rank == 1 {
                    first_block_lane_one
                } else {
                    rank % radix
                })
            })
            .collect::<Vec<_>>()
    };
    let cases = [
        ("7 > amount", 5, 8, cross_block_ranks(4, 1, 3, 2, 1)),
        ("amount > 1", -3, 4, cross_block_ranks(8, 5, 4, 4, 5)),
        ("amount != 1", -3, 4, cross_block_ranks(8, 5, 4, 4, 5)),
        ("amount < 1", -3, 4, (0_u32..8).map(u128::from).collect()),
        ("amount = 2", -3, 4, (0_u32..8).map(u128::from).collect()),
        ("amount <= 1", -3, 4, (0_u32..8).map(u128::from).collect()),
        ("amount >= 1", -3, 4, cross_block_ranks(8, 4, 3, 3, 4)),
    ];
    for (expression, lower, upper, ranks) in cases {
        let bounds = route::bounds(AMPLE);
        let mut ctx = route::root(&bounds);
        let (world, binding, state_bytes) = bound_model(expression, lower, upper, &mut ctx);
        let batch = prepared_batch(
            &binding,
            &ranks,
            NativeCandidatePhase::Postcondition,
            &state_bytes,
            0,
        );
        let system = ModelSystem::new(world.simulation(), &mut ctx).expect("the model admits");
        let state = system
            .initial_states(&ctx)
            .expect("the model has an admitted initial state")[0]
            .clone();
        let object_type = system
            .type_identity(&world.key("Cell"))
            .expect("the checked Cell type is available");
        let selected_clause = binding.operation().postconditions[0].identity.clone();
        let evaluated = system
            .operation_cases(
                &state,
                object_type.clone(),
                "step",
                object_type,
                &|identity: NodeKey| identity == selected_clause,
                &mut ctx,
            )
            .expect("the checked CPU operation evaluates the selected clause");
        assert_eq!(evaluated.enabled, (upper - lower + 1) as usize);
        assert!(evaluated.undecided.is_empty());
        let cpu = ranks
            .iter()
            .map(|rank| {
                let argument = Integer::from(lower + *rank as i64);
                evaluated.steps.iter().any(|step| {
                    matches!(step.arguments.first(), Some(Value::Integer(actual)) if actual == &argument)
                })
            })
            .collect::<Vec<_>>();
        let clause_dump = format!("{:#?}", binding.operation().postconditions[0].nodes);
        if ranks.len() > U32_BLOCK_THREADS as usize {
            assert_eq!(ranks.len(), U32_BLOCK_THREADS as usize + 2);
        }
        let reply = verifier_with_limits(
            binding,
            NonZeroUsize::new(ranks.len()).expect("nonzero row limit"),
            ranks.len() * 8,
            Cancel::new(),
        )
        .verify(&batch)
        .unwrap_or_else(|error| {
            panic!("the CUDA provider verifies {expression}: {error:?}; nodes={clause_dump}")
        });
        batch
            .validate_reply(&reply)
            .expect("the verifier returns every row in exact ordinal order");
        let actual: Vec<_> = reply
            .outcomes
            .iter()
            .map(|outcome| outcome.disposition == NativeCandidatePhaseDisposition::Accepted)
            .collect();
        assert_eq!(actual, cpu, "CPU/GPU parity for {expression}");
        if expression == "7 > amount"
            || expression == "amount > 1"
            || expression == "amount != 1"
            || expression == "amount >= 1"
        {
            assert_eq!(actual[0], true, "first block lane zero control");
            assert_eq!(actual[1], false, "first block lane one control");
            let block_two = U32_BLOCK_THREADS as usize;
            assert_eq!(
                actual[block_two], false,
                "block two lane zero uses the first case-specific rank"
            );
            assert_eq!(
                actual[block_two + 1],
                true,
                "block two lane one uses a distinct case-specific rank"
            );
        }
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
    }
}
