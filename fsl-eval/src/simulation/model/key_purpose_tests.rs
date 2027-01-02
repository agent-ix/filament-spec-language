// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real Source/Bare key and restore component controls; no C1 entry activation.

use super::native_ir::{NativeInitialStates, NativeStateLayout};
use super::packed::PackedLayout;
use super::{ModelKeyError, ModelSimState, ModelSystem, PackageModelInput};
use super::{
    NativeCandidateAdvance, NativeCandidateAdvanceAllowance, NativeCandidateCursor,
    NativeExpansionCandidate, NativeExpansionCandidateDisposition, NativeExpansionError,
    NativeExpansionOrdinal, NativeExpansionParent, NativeExpansionProviderStop,
    NativeKernelProviderFailure, NativeParentFindings, NativeSuccessorKernel,
};
use crate::simulation::{
    NativeCandidateWrite, NativeModelIr, NativeParentOrdinal, NativeRowOrdinal,
};
use filament_exact::{Bounds, Cancel, CancelCause, PhysicalStop, Stop};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_package::{BarePackage, BareSupply, EmitLimits, V2ReadLimits};
use ix_trace_rs::trace;

/// Run `run` under a route-root context over `bounds` whose builder and
/// pending owners hold `bytes` each.
fn with_storage<R>(
    bounds: &Bounds,
    bytes: u64,
    run: impl FnOnce(&mut crate::context::EvalContext<'_>) -> R,
) -> R {
    let mut ctx = crate::context::EvalContext::route_root(
        bounds,
        filament_eval::StorageLimits {
            pending_bytes: bytes,
            builder_bytes: bytes,
        },
        crate::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.session_bytes",
        },
    );
    run(&mut ctx)
}

fn fixture(run: impl FnOnce(ModelSystem<'_>, ModelSystem<'_>)) {
    fixture_with_source(
        b"language \"ix:native\" edition \"1-draft\"; profile v = \"filament.model.complete/v1\"; model M = \"example/config-version\"; function noop using v(): Boolean pure { true }",
        run,
    )
}

/// Run `run` with a fresh route-root context under generous value limits, as
/// the model tests' route roots do.
pub(super) fn with_context<R>(run: impl FnOnce(&mut crate::context::EvalContext<'_>) -> R) -> R {
    let bounds = Bounds::new(crate::test_support::value_limits(), Cancel::new());
    let mut ctx = crate::context::EvalContext::route_root(
        &bounds,
        filament_eval::StorageLimits {
            pending_bytes: 1 << 20,
            builder_bytes: 1 << 20,
        },
        crate::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.session_bytes",
        },
    );
    run(&mut ctx)
}

/// The same native source/package owners for sibling model API controls.
pub(super) fn fixture_with_source(
    source: &[u8],
    run: impl FnOnce(ModelSystem<'_>, ModelSystem<'_>),
) {
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    let kernel_bounds = Bounds::new(crate::test_support::value_limits(), Cancel::new());
    let kernel_storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 30);
    let packages = fsl_model_intake::package_input(
        [include_bytes!("../../../../examples/config-version/model.semantic-ir.json").as_slice()],
        &kernel_bounds,
        &kernel_storage,
    )
    .expect("original config-version model document");
    let parser = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser,
        fsl_foundation::SourceIdentity::new("test", "key-purpose"),
        "key-purpose.native",
        source,
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("original native source parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("original source forms");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        &kernel_bounds,
        &kernel_storage,
    )
    .expect("original model selection");
    let graph = fsl_semantics::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "key-purpose".to_owned(),
        unit,
        models,
        Vec::new(),
        &kernel_bounds,
        &kernel_storage,
    )
    .expect("original checked declarations")
    .check(
        filament_semantic_value::checking::CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &crate::value::S6aRewardEvaluator,
    )
    .expect("original checker accepts the fixture");
    let package = fsl_package::CheckedPackage::link(graph);
    let identity = fsl_semantics::model::observation::DocumentRef {
        authority: "test".to_owned(),
        identity: "key-purpose".to_owned(),
    };
    let snapshots = std::collections::BTreeMap::from([(
        identity.clone(),
        serde_json::to_vec(&serde_json::json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "key-purpose"},
            "observation": "current", "model": {"identity": "example/config-version"},
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": [{
                "population": "ix://example/config-version/config_history", "complete": true,
                "objects": [{"key": "c1", "type": "ix://example/config-version/ConfigVersion",
                    "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}}]
            }]
        }))
        .expect("original snapshot encoding"),
    )]);
    let request = super::ModelSimulationRequest {
        input: super::ModelCheckInput::source(&package),
        packages: &packages,
        snapshots: &snapshots,
        initial: vec![identity],
        universes: vec![super::PopulationUniverse {
            population: filament_checked::key::DeclarationKey {
                package: "example/config-version".to_owned(),
                node: "ix://example/config-version/config_history".to_owned(),
            },
            keys: vec!["c1".to_owned()],
        }],
        limits: crate::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: fsl_semantics::model::observation::ObservationLimits::default(),
            expansion: super::ExpansionLimits {
                max_candidates: 1_000_000,
            },
            emit: EmitLimits::fixture(),
        },
    };
    let source = with_context(|ctx| ModelSystem::new(request.clone(), ctx))
        .expect("original checked Source model");
    let read = fsl_package::read_evaluation_package(
        &package,
        fsl_semantics::library::LibraryName::new(package.checked().package_name()).unwrap(),
        &packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("strict admission of the same checked emission");
    let (witness_bounds, witness_storage) = fsl_package_base::V2ReadLimits::fixture()
        .execution_resources(&filament_exact::Cancel::new());
    let identities = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &witness_bounds,
        &witness_storage,
    )
    .expect("actual identity rows");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &witness_bounds,
        &witness_storage,
    )
    .expect("actual equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &witness_bounds,
            &witness_storage,
        )
        .expect("strict native supply");
    let input = PackageModelInput::of_bounded(
        &bare,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &witness_bounds,
        &witness_storage,
    )
    .expect("original Bare model intake");
    let mut bare_request = request;
    bare_request.input = input.input();
    let bare_system = with_context(|ctx| ModelSystem::new(bare_request, ctx))
        .expect("strict Bare original model");
    run(source, bare_system);
}

/// The first generated initial state, built under the test route.
fn first(system: &ModelSystem<'_>) -> ModelSimState {
    with_context(|ctx| {
        system
            .generated_initial()
            .pull(ctx)
            .expect("actual native first state")
            .expect("original initial producer succeeds")
    })
}

#[trace("FR-120-AC-42", "FR-120-AC-4")]
#[test]
fn source_and_strict_bare_share_original_key_bytes_and_restore() {
    fixture(|source, bare| {
        let mut keys = Vec::new();
        for system in [&source, &bare] {
            let state = first(system);
            let key = with_context(|ctx| {
                system.state_key_bytes_with_budget(&state, IdentityLimits::default(), ctx)
            })
            .expect("native key");
            let restored =
                with_context(|ctx| system.restore_state_key(&key, IdentityLimits::default(), ctx))
                    .expect("same-caller original typed restoration");
            let restored_key = with_context(|ctx| {
                system.state_key_bytes_with_budget(&restored, IdentityLimits::default(), ctx)
            })
            .expect("original restored state key");
            assert_eq!(restored_key, key);
            keys.push(key);
        }
        assert_eq!(
            keys[0], keys[1],
            "same checked Source and strict Bare identity"
        );
    });
}

#[trace("FR-1097-AC-7")]
#[test]
fn packed_row_layout_round_trips_a_reader_owned_integer_field() {
    use crate::simulation::runtime_contract::{RowLayout, RowLayoutErrorCode};
    use fsl_eval_kernel::row_view::ValueRef;

    fixture(|source, bare| {
        let layout =
            with_context(|ctx| <PackedLayout as RowLayout>::try_new(&source, ctx.bounds()))
                .expect("checked source prepares a canonical row layout");
        let independently_admitted =
            with_context(|ctx| <PackedLayout as RowLayout>::try_new(&bare, ctx.bounds()))
                .expect("separately admitted model prepares a canonical row layout");
        assert_ne!(
            layout, independently_admitted,
            "structurally equal layouts from distinct ModelSystem owners stay separate"
        );
        let state = first(&source);
        with_context(|ctx| {
            let mut output = fsl_eval_kernel::row_view::RowBuffer::new();
            <PackedLayout as RowLayout>::encode(&layout, &state, &mut output, ctx.bounds())
                .expect("checked initial state encodes");
            let row = output
                .try_row(layout.schema())
                .expect("encoded row matches the prepared schema");
            let field = layout.field(layout.schema().field_id(0)).unwrap();
            let other = independently_admitted
                .field(independently_admitted.schema().field_id(0))
                .unwrap();
            assert!(matches!(
                <PackedLayout as RowLayout>::read(
                    &independently_admitted,
                    row,
                    &other,
                ),
                Err(error) if error.code == RowLayoutErrorCode::WrongSchema
            ));
            assert!(matches!(
                <PackedLayout as RowLayout>::read(&layout, row, &field)
                    .expect("checked integer field reads"),
                ValueRef::Integer(bytes) if bytes == b"1"
            ));
        });
    });
}

/// The key's builder bytes are held on the route's builder owner: the
/// smallest admitting bound admits, one byte below it is the storage stop.
#[trace("FR-120-AC-42")]
#[test]
fn source_and_strict_bare_key_work_stops_on_a_small_builder_budget() {
    fixture(|source, bare| {
        for system in [&source, &bare] {
            let state = first(system);
            let bounds = Bounds::new(crate::test_support::value_limits(), Cancel::new());
            let encode = |bytes: u64| {
                with_storage(&bounds, bytes, |ctx| {
                    system.state_key_bytes_with_budget(&state, IdentityLimits::default(), ctx)
                })
            };
            let expected = encode(1 << 20).expect("an ample builder owner admits the key");
            let (mut low, mut high) = (0_u64, 1_u64 << 20);
            while low < high {
                let middle = low + (high - low) / 2;
                if encode(middle).is_ok() {
                    high = middle;
                } else {
                    low = middle + 1;
                }
            }
            assert!(low > 0, "the key holds builder bytes");
            assert_eq!(encode(low).expect("the held bytes admit"), expected);
            assert!(
                matches!(
                    encode(low - 1),
                    Err(ModelKeyError::Stopped(record))
                        if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                ),
                "one byte below the held bytes is the storage stop"
            );
        }
    });
}

#[trace("FR-120-AC-42")]
#[test]
fn source_and_strict_bare_cancel_before_key_work_keeps_the_observed_cause() {
    fixture(|source, bare| {
        for system in [&source, &bare] {
            let state = first(system);
            let cancel = Cancel::new();
            cancel.cancel(CancelCause::Requested);
            let bounds = Bounds::new(crate::test_support::value_limits(), cancel);
            assert!(matches!(
                with_storage(&bounds, 1 << 20, |ctx| {
                    system.state_key_bytes_with_budget(&state, IdentityLimits::default(), ctx)
                }),
                Err(ModelKeyError::Stopped(record))
                    if record.cause == fsl_foundation::stop_record::StopCause::Cancelled
            ));
        }
    });
}

struct RangeFixtureKernel {
    ir: std::sync::Arc<NativeModelIr>,
}

struct RangeFixtureCursor {
    rows: Vec<NativeExpansionCandidate>,
    position: usize,
}

impl NativeCandidateCursor for RangeFixtureCursor {
    fn next_candidate(&mut self) -> Result<Option<NativeExpansionCandidate>, NativeExpansionError> {
        let Some(row) = self.rows.get(self.position) else {
            return Ok(None);
        };
        self.position += 1;
        let mut candidate = NativeExpansionCandidate {
            parent: row.parent,
            ordinal: row.ordinal,
            global_ordinal: row.global_ordinal,
            model: row.model.clone(),
            operation: row.operation,
            receiver: row.receiver,
            argument_ranks: row.argument_ranks.clone(),
            predecessor: row.predecessor.clone(),
            disposition: row.disposition,
            post_state: row.post_state.clone(),
            writes: row.writes.clone(),
            invariants: row.invariants.clone(),
            transition_key: None,
        };
        candidate.transition_key = None;
        Ok(Some(candidate))
    }

    fn advance_bounded(
        &mut self,
        allowance: NativeCandidateAdvanceAllowance,
    ) -> Result<NativeCandidateAdvance, NativeExpansionError> {
        let Some(row) = self.rows.get(self.position) else {
            return Ok(NativeCandidateAdvance::Complete);
        };
        let output_bytes = (std::mem::size_of::<NativeExpansionCandidate>()
            + row.argument_ranks.capacity() * std::mem::size_of::<u128>()
            + row.post_state.as_ref().map_or(0, Vec::capacity)
            + row.writes.capacity() * std::mem::size_of::<NativeCandidateWrite>())
            as u64;
        let scratch_bytes = output_bytes.saturating_add(row.predecessor.len() as u64);
        if output_bytes > allowance.output_bytes || scratch_bytes > allowance.scratch_bytes {
            return Ok(NativeCandidateAdvance::Paused {
                required_output_bytes: output_bytes,
                required_scratch_bytes: scratch_bytes,
            });
        }
        self.next_candidate().map(|candidate| match candidate {
            Some(candidate) => NativeCandidateAdvance::Candidate {
                candidate,
                output_bytes,
                scratch_bytes,
            },
            None => NativeCandidateAdvance::Complete,
        })
    }
}

impl NativeSuccessorKernel for RangeFixtureKernel {
    fn invariant_outcomes<'a>(
        &'a self,
        _system: &ModelSystem<'_>,
        _parent: NativeExpansionParent<'_>,
        _ctx: &mut crate::context::EvalContext<'_>,
    ) -> Option<Result<NativeParentFindings<'a>, NativeExpansionError>> {
        Some(Ok(NativeParentFindings {
            model: &self.ir,
            outcomes: Vec::new(),
        }))
    }

    fn invariant_outcome_bounds(&self) -> Option<(u64, u64)> {
        Some((0, 0))
    }

    fn candidate_cursor_setup_scratch_bytes(&self, parent_bytes: u64) -> Option<u64> {
        let cursor = u64::try_from(std::mem::size_of::<RangeFixtureCursor>()).ok()?;
        let candidate = u64::try_from(std::mem::size_of::<NativeExpansionCandidate>()).ok()?;
        let arc_header = u64::try_from(3 * std::mem::size_of::<usize>()).ok()?;
        parent_bytes
            .checked_add(cursor)?
            .checked_add(candidate)?
            .checked_add(arc_header)
    }

    fn supports_candidate_cursor(&self) -> bool {
        true
    }

    fn candidate_cursor<'a>(
        &'a self,
        _system: &'a ModelSystem<'_>,
        parent: NativeExpansionParent<'_>,
        _ctx: &'a mut crate::context::EvalContext<'_>,
    ) -> Option<Result<Box<dyn NativeCandidateCursor + 'a>, NativeExpansionError>> {
        let NativeExpansionParent::Packed(bytes) = parent else {
            return Some(Err(NativeExpansionError::Provider(
                NativeExpansionProviderStop {
                    ordinal: NativeExpansionOrdinal(0),
                    failure: NativeKernelProviderFailure::MalformedOutput,
                },
            )));
        };
        let rows = if bytes.first() == Some(&1) {
            vec![NativeExpansionCandidate {
                parent: NativeParentOrdinal(0),
                ordinal: NativeExpansionOrdinal(0),
                global_ordinal: NativeRowOrdinal(0),
                model: self.ir.clone(),
                operation: 0,
                receiver: 0,
                argument_ranks: Vec::new(),
                predecessor: std::sync::Arc::from(bytes),
                disposition: NativeExpansionCandidateDisposition::PreconditionRejected,
                post_state: None,
                writes: Vec::new(),
                invariants: Vec::new(),
                transition_key: None,
            }]
        } else {
            Vec::new()
        };
        Some(Ok(Box::new(RangeFixtureCursor { rows, position: 0 })))
    }
}

#[test]
fn range_session_runs_active_empty_active_parents_with_global_continuity() {
    fixture(|system, _| {
        let ir = std::sync::Arc::new(NativeModelIr {
            layout: NativeStateLayout {
                objects: Vec::new(),
                references: Vec::new(),
                bit_len: 0,
            },
            initial: NativeInitialStates::ReferenceGenerator,
            operations: Vec::new(),
            invariants: Vec::new(),
        });
        assert!(system
            .native_successors
            .set(super::InstalledNativeKernel {
                kernel: std::sync::Arc::new(RangeFixtureKernel { ir: ir.clone() }),
                model: ir,
                retained: 0,
                owner: None,
            })
            .is_ok());
        with_context(|ctx| {
            let parents = super::native_ir::NativeParentRange::new(vec![
                super::native_ir::NativePackedParentRow {
                    ordinal: NativeParentOrdinal(1),
                    packed_state: vec![1],
                },
                super::native_ir::NativePackedParentRow {
                    ordinal: NativeParentOrdinal(2),
                    packed_state: vec![0],
                },
                super::native_ir::NativePackedParentRow {
                    ordinal: NativeParentOrdinal(3),
                    packed_state: vec![1],
                },
            ])
            .unwrap();
            let mut range = super::NativeExpansionRangeSession::new(&parents, NativeRowOrdinal(0));
            let mut observed = Vec::new();
            loop {
                let start = range
                    .start_next_parent(&system, ctx, 1 << 20, 1 << 20)
                    .expect("parent preflight succeeds");
                let super::NativeExpansionSessionStart::Ready(mut session) = start else {
                    break;
                };
                let page = session.next_page(4, 1 << 20, 1 << 20);
                observed.push((page.parent, page.events.len(), page.next_global_ordinal));
                drop(session);
                assert!(range.commit_complete_parent(&page));
            }
            assert_eq!(
                observed,
                vec![
                    (NativeParentOrdinal(1), 1, NativeRowOrdinal(1)),
                    (NativeParentOrdinal(2), 0, NativeRowOrdinal(1)),
                    (NativeParentOrdinal(3), 1, NativeRowOrdinal(2)),
                ]
            );
        });
    });
}

#[test]
fn decimal_transition_keys_follow_typed_rank_order_and_match_shared_encoder() {
    fixture(|system, _| {
        let transitions = ["2", "10"].map(|argument| {
            filament_semantic_value::model_transition::ModelTransition::new(
                "step".to_owned(),
                Some("receiver".to_owned()),
                vec![argument.to_owned()],
                filament_canonical::Limits::new(1_000_000),
            )
            .expect("valid decimal transition")
        });
        let keys = transitions
            .iter()
            .map(|transition| {
                system
                    .shared_transition_key(transition)
                    .expect("canonical identity encoding")
            })
            .collect::<Vec<_>>();
        assert_ne!(keys[0], keys[1]);
        for (transition, key) in transitions.iter().zip(keys) {
            assert_eq!(
                key.as_ref(),
                crate::simulation::key::canonical_bytes(transition, system.identity_limits(),)
                    .expect("same canonical encoder")
            );
        }
    });
}
