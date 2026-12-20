// SPDX-License-Identifier: AGPL-3.0-or-later
//! One canonical projection for source and admitted composition slot identities.

use std::cell::RefCell;

use filament_canonical::{Encode, Sink, Writer};
use filament_contract_model::{NativeJoinBudget, NativeJoinLocus};
use filament_exact::{Needed, NodeKey, NodePathIter, PhysicalStop, Stop, StorageLease};
use fsl_foundation::node_wire::{project_node_key, NodeIdentitySink};
use ix_trace_rs::implements;

use super::from_package::ItemKeyInput;
use super::key::{ClaimKind, FairnessKey, ItemKey, KeyWireError, TemporalItemKind, TemporalKey};

/// Native materialization never turns a stop into a wire refusal.
#[derive(Debug, thiserror::Error)]
pub(super) enum KeyBuildRefusal {
    /// The original operation's bounds, storage owner or cancellation
    /// stopped the materialization.
    #[error("native key materialization stopped: {stop:?} at {locus:?}")]
    Stopped { stop: Stop, locus: NativeJoinLocus },
    #[error(transparent)]
    Canonical(#[from] filament_canonical::Error),
    #[error(transparent)]
    Wire(#[from] KeyWireError),
}

/// The original operation's context of one key materialization: each unit of
/// work observes its cancellation and bounds, and every byte the
/// materialization retains is leased from its storage owner before it is
/// allocated. With no context the materialization runs unaccounted, as the
/// source declaration readers do.
struct Scope<'a> {
    budget: Option<&'a NativeJoinBudget>,
    locus: NativeJoinLocus,
    held: RefCell<Option<StorageLease>>,
    stop: RefCell<Option<Stop>>,
}
impl<'a> Scope<'a> {
    fn new(
        budget: Option<&'a mut NativeJoinBudget>,
        locus: NativeJoinLocus,
    ) -> Result<Self, KeyBuildRefusal> {
        let scope = Self {
            budget: budget.map(|budget| &*budget),
            locus,
            held: RefCell::new(None),
            stop: RefCell::new(None),
        };
        scope.finish(scope.work(0))?;
        Ok(scope)
    }
    /// Record the first stop and refuse the step it ended.
    fn stopped(&self, stop: Stop) -> filament_canonical::Error {
        let requested = match &stop {
            Stop::Physical(PhysicalStop::Allocation { requested_bytes }) => *requested_bytes,
            _ => 0,
        };
        self.stop.borrow_mut().get_or_insert(stop);
        filament_canonical::Error::ReservationDenied { requested }
    }
    fn reserve(&self, bytes: u128) -> Result<(), filament_canonical::Error> {
        let Some(budget) = self.budget else {
            return Ok(());
        };
        self.work(0)?;
        let bytes = u64::try_from(bytes).map_err(|_| {
            self.stopped(Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }))
        })?;
        let mut held = self.held.borrow_mut();
        let leased = match held.as_mut() {
            Some(lease) => lease
                .bytes()
                .checked_add(bytes)
                .ok_or(Stop::Physical(PhysicalStop::Capacity {
                    requested: Needed::Unrepresentable,
                }))
                .and_then(|total| lease.resize(total)),
            None => budget.storage().reserve(bytes).map(|lease| {
                *held = Some(lease);
            }),
        };
        drop(held);
        leased.map_err(|stop| self.stopped(stop))
    }
    fn work(&self, _amount: u128) -> Result<(), filament_canonical::Error> {
        if let Some(budget) = self.budget {
            budget.bounds().poll().map_err(|stop| self.stopped(stop))?;
        }
        Ok(())
    }
    fn text(&self, text: &str) -> Result<(), filament_canonical::Error> {
        self.work(1 + text.len() as u128)
    }
    fn finish<T>(
        &self,
        result: Result<T, filament_canonical::Error>,
    ) -> Result<T, KeyBuildRefusal> {
        if let Some(stop) = self.stop.borrow_mut().take() {
            return Err(KeyBuildRefusal::Stopped {
                stop,
                locus: self.locus,
            });
        }
        Ok(result?)
    }
    fn metered(&self) -> bool {
        self.budget.is_some()
    }
}

struct Reservation<'s, 'b>(&'s Scope<'b>);
impl filament_canonical::Reservation for Reservation<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        self.0
            .reserve(bytes as u128)
            .map_err(|_| filament_canonical::ReservationDenied)
    }
}
struct Output<'s, 'b> {
    scope: &'s Scope<'b>,
    bytes: Vec<u8>,
}
impl Sink for Output<'_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
        self.scope.work(bytes.len() as u128)?;
        let needed = self.bytes.len().checked_add(bytes.len()).ok_or(
            filament_canonical::Error::Allocation {
                requested: usize::MAX,
            },
        )?;
        if needed > self.bytes.capacity() {
            let target = needed.max(self.bytes.capacity().saturating_mul(2));
            self.scope
                .reserve((target - self.bytes.capacity()) as u128)?;
            self.bytes
                .try_reserve_exact(target - self.bytes.len())
                .map_err(|_| filament_canonical::Error::Allocation { requested: target })?;
        }
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

// Display spelling is a semantic value in the existing scheduling fallback.
// The shared traversal admits its own stack instead of invoking Display's
// private, allocating traversal.
struct DisplayProjection<'s, 'b> {
    output: Output<'s, 'b>,
    ordinals: Vec<u64>,
    package: bool,
}
fn reserve_display<T>(
    scope: &Scope<'_>,
    values: &mut Vec<T>,
) -> Result<(), filament_canonical::Error> {
    if values.len() == values.capacity() {
        let target = values.capacity().saturating_mul(2).max(1);
        scope.reserve(((target - values.capacity()) * std::mem::size_of::<T>()) as u128)?;
        values
            .try_reserve_exact(target - values.len())
            .map_err(|_| filament_canonical::Error::Allocation { requested: target })?;
    }
    Ok(())
}
struct DisplayOutput<'a, 's, 'b> {
    output: &'a mut Output<'s, 'b>,
    error: Option<filament_canonical::Error>,
}
impl std::fmt::Write for DisplayOutput<'_, '_, '_> {
    fn write_str(&mut self, text: &str) -> std::fmt::Result {
        match self.output.write_bytes(text.as_bytes()) {
            Ok(()) => Ok(()),
            Err(error) => {
                self.error = Some(error);
                Err(std::fmt::Error)
            }
        }
    }
}
impl DisplayProjection<'_, '_> {
    fn formatted(
        &mut self,
        args: std::fmt::Arguments<'_>,
    ) -> Result<(), filament_canonical::Error> {
        let mut writer = DisplayOutput {
            output: &mut self.output,
            error: None,
        };
        let _ = std::fmt::write(&mut writer, args);
        if let Some(error) = writer.error {
            return Err(error);
        }
        // Borrowed str Debug and integer Display have no independent failure.
        // The paid sink records their only possible formatting refusal.
        Ok(())
    }
}
impl NodeIdentitySink for DisplayProjection<'_, '_> {
    type Error = filament_canonical::Error;
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.output.scope.work(1)
    }
    fn begin_object(&mut self) -> Result<(), Self::Error> {
        if !self.ordinals.is_empty() {
            self.output.write_bytes(b"node(")?;
        }
        reserve_display(self.output.scope, &mut self.ordinals)?;
        self.ordinals.push(0);
        Ok(())
    }
    #[ix_trace_rs::string_edge]
    fn name(&mut self, name: &'static str) -> Result<(), Self::Error> {
        self.package = name == "package";
        Ok(())
    }
    fn ordinal(&mut self, ordinal: u64) -> Result<(), Self::Error> {
        self.output.scope.work(1)?;
        if let Some(frame) = self.ordinals.last_mut() {
            *frame = ordinal;
        }
        Ok(())
    }
    fn text(&mut self, text: &str) -> Result<(), Self::Error> {
        self.output.scope.text(text)?;
        if self.package {
            self.output.write_bytes(text.as_bytes())?;
            self.output.write_bytes(b":[")
        } else {
            self.formatted(format_args!("{text:?},"))
        }
    }
    fn begin_array(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn end_array(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn end_object(&mut self) -> Result<(), Self::Error> {
        if let Some(ordinal) = self.ordinals.pop() {
            self.formatted(format_args!("]:{ordinal}"))?;
        }
        if !self.ordinals.is_empty() {
            self.output.write_bytes(b"),")?;
        }
        self.package = false;
        Ok(())
    }
    fn push_path<'a>(
        &mut self,
        stack: &mut Vec<NodePathIter<'a>>,
        path: NodePathIter<'a>,
    ) -> Result<(), Self::Error> {
        reserve_display(self.output.scope, stack)?;
        stack.push(path);
        Ok(())
    }
}
pub(super) fn node_display_text(
    node: &NodeKey,
    budget: Option<&mut NativeJoinBudget>,
) -> Result<String, KeyBuildRefusal> {
    let scope = Scope::new(budget, locus())?;
    let mut projection = DisplayProjection {
        output: Output {
            scope: &scope,
            bytes: Vec::new(),
        },
        ordinals: Vec::new(),
        package: false,
    };
    let result = project_node_key(node, &mut projection);
    scope.finish(result)?;
    scope.finish(scope.work(projection.output.bytes.len() as u128))?;
    String::from_utf8(projection.output.bytes).map_err(|_| KeyWireError.into())
}

struct Subject<'a, 'b> {
    identity: &'a str,
    scope: &'a Scope<'b>,
}
impl Encode for Subject<'_, '_> {
    #[implements("FSpec-FR-491-AC-9")]
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        self.scope.work(1)?;
        writer.begin_object()?;
        writer.name("identity")?;
        self.scope.text(self.identity)?;
        writer.string(self.identity)?;
        for name in ["initial_states", "proof_bounds", "universes"] {
            self.scope.work(1)?;
            writer.name(name)?;
            writer.begin_array()?;
            writer.end_array()?;
        }
        writer.end_object()
    }
}
fn encode(value: &impl Encode, scope: &Scope<'_>) -> Result<String, KeyBuildRefusal> {
    let mut output = Output {
        scope,
        bytes: Vec::new(),
    };
    let result = if scope.metered() {
        filament_canonical::encode_with_reservation(
            &mut output,
            value,
            filament_canonical::Limits::new(u64::MAX),
            &mut Reservation(scope),
        )
    } else {
        filament_canonical::encode(
            &mut output,
            value,
            filament_canonical::Limits::new(u64::MAX),
        )
    };
    scope.finish(result)?;
    scope.finish(scope.work(output.bytes.len() as u128))?;
    String::from_utf8(output.bytes).map_err(|_| KeyWireError.into())
}

#[implements("FSpec-FR-492-AC-18")]
pub(super) fn subject_text(identity: &str) -> Result<String, KeyWireError> {
    let scope = Scope::new(None, locus()).map_err(|_| KeyWireError)?;
    encode(
        &Subject {
            identity,
            scope: &scope,
        },
        &scope,
    )
    .map_err(|_| KeyWireError)
}
pub(super) fn subject_text_with_budget(
    identity: &str,
    budget: &mut NativeJoinBudget,
) -> Result<String, KeyBuildRefusal> {
    let scope = Scope::new(Some(budget), locus())?;
    encode(
        &Subject {
            identity,
            scope: &scope,
        },
        &scope,
    )
}

fn locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::Package,
        form: "composition_item_key",
    }
}
pub(super) fn fairness_key(
    constraint: &filament_semantic_value::fairness::FairnessConstraint,
) -> Result<FairnessKey, KeyWireError> {
    let scope = Scope::new(None, locus()).map_err(|_| KeyWireError)?;
    Ok(FairnessKey::from_canonical(
        encode(constraint, &scope).map_err(|_| KeyWireError)?,
    ))
}
pub(super) fn fairness_keys_with_budget(
    constraints: &[filament_semantic_value::fairness::FairnessConstraint],
    budget: &mut NativeJoinBudget,
) -> Result<Vec<FairnessKey>, KeyBuildRefusal> {
    let scope = Scope::new(Some(budget), locus())?;
    if !constraints.is_empty() {
        scope.finish(
            scope.reserve((constraints.len() * std::mem::size_of::<FairnessKey>()) as u128),
        )?;
    }
    let mut keys = Vec::with_capacity(constraints.len());
    for constraint in constraints {
        scope.finish(scope.work(1))?;
        keys.push(FairnessKey::from_canonical(encode(constraint, &scope)?));
    }
    Ok(keys)
}

pub(super) fn item_key(
    input: ItemKeyInput<'_>,
    budget: Option<&mut NativeJoinBudget>,
) -> Result<ItemKey, KeyBuildRefusal> {
    let scope = Scope::new(budget, locus())?;
    item(input, &scope)
}
#[implements("FSpec-FR-491-AC-9")]
fn item(mut input: ItemKeyInput<'_>, scope: &Scope<'_>) -> Result<ItemKey, KeyBuildRefusal> {
    scope.finish(scope.work(1))?;
    let temporal = if input.kind == ClaimKind::TemporalSatisfaction {
        if scope.metered() {
            // In-place insertion is the repository's bounded sorting pattern:
            // each actual UTF-8 comparison and movement can refuse immediately.
            for at in 1..input.fairness.len() {
                let mut next = at;
                while next > 0 {
                    let left = input.fairness[next - 1].canonical().as_bytes();
                    let right = input.fairness[next].canonical().as_bytes();
                    let mut order = std::cmp::Ordering::Equal;
                    let mut left = left.iter();
                    let mut right = right.iter();
                    loop {
                        scope.finish(scope.work(1))?;
                        match (left.next(), right.next()) {
                            (Some(a), Some(b)) => {
                                order = a.cmp(b);
                                if !order.is_eq() {
                                    break;
                                }
                            }
                            (None, None) => break,
                            (None, Some(_)) => {
                                order = std::cmp::Ordering::Less;
                                break;
                            }
                            (Some(_), None) => {
                                order = std::cmp::Ordering::Greater;
                                break;
                            }
                        }
                    }
                    if !order.is_gt() {
                        break;
                    }
                    scope.finish(scope.work(1))?;
                    input.fairness.swap(next - 1, next);
                    next -= 1;
                }
            }
        } else {
            input.fairness.sort();
        }
        Some(TemporalKey {
            subject: encode(
                &Subject {
                    identity: input.subject_identity,
                    scope,
                },
                scope,
            )?,
            item_kind: TemporalItemKind::Formula,
            fairness: input.fairness,
            stutter_closure: input.stutter_closure,
        })
    } else {
        None
    };
    if !input.assumptions.is_empty() {
        scope.finish(scope.reserve(
            (input.assumptions.len() * std::mem::size_of::<u64>()) as u128,
        ))?;
        scope.finish(scope.work(input.assumptions.len() as u128))?;
    }
    Ok(ItemKey {
        component_package: None,
        assumptions: input.assumptions.to_vec(),
        claim: input.claim,
        kind: input.kind,
        temporal,
        correspondence: input.correspondence,
        premises: Vec::new(),
        extent: input.extent,
    })
}

#[cfg(test)]
mod tests {
    use super::super::key::ExtentClass;
    use super::super::test_values::{display, effective, node_key, origin};
    use super::*;
    use filament_exact::{Bounds, Cancel, CancelCause, PathSegment, StorageBudget, StorageClass};
    use filament_semantic_value::fairness::{
        FairnessConstraint, FairnessGranularity, FairnessKind, FairnessOperation,
    };
    use filament_semantic_value::provenance::OccurrenceKey;

    fn assumption() -> NodeKey {
        let child = node_key("child", vec![PathSegment::Text("μ".into())], 0);
        node_key(
            "owner",
            vec![PathSegment::Text("clause".into()), PathSegment::Node(child)],
            3,
        )
    }
    /// A native context over generous bounds observing `cancel`, with
    /// `storage` live bytes.
    fn native(storage: u64, cancel: &Cancel) -> (Bounds, StorageBudget, NativeJoinBudget) {
        let bounds = Bounds::new(fsl_replay_spine::route::test_limits(), cancel.clone());
        let owner = StorageBudget::new(StorageClass::Workspace, storage);
        let native = NativeJoinBudget::new(u64::MAX, storage).with_execution(&bounds, &owner);
        (bounds, owner, native)
    }
    fn constraints() -> Vec<FairnessConstraint> {
        let operation = FairnessOperation::new(effective("model", "T"), "send".into());
        vec![
            FairnessConstraint::new(
                FairnessKind::Weak,
                operation.clone(),
                FairnessGranularity::Whole,
            ),
            FairnessConstraint::new(
                FairnessKind::Strong,
                operation.clone(),
                FairnessGranularity::Each,
            ),
            FairnessConstraint::new(FairnessKind::Strong, operation, FairnessGranularity::Each),
        ]
    }
    fn input<'a>(assumptions: &'a [u64], fairness: Vec<FairnessKey>) -> ItemKeyInput<'a> {
        ItemKeyInput {
            claim: OccurrenceKey::new(assumption(), origin("claim", 0)),
            kind: ClaimKind::TemporalSatisfaction,
            subject_identity: "library using model",
            assumptions,
            fairness,
            stutter_closure: true,
            correspondence: None,
            extent: ExtentClass::Unbounded,
        }
    }

    /// Trace: FR-1044-AC-10, FR-251-AC-49
    #[test]
    fn original_declaration_display_preserves_spelling_and_leased_scratch() {
        let leaf = node_key(
            "pkg:α",
            vec![PathSegment::Text("quote\"\n\t\0μ".into())],
            filament_exact::MAX_NODE_ORDINAL,
        );
        let root = node_key(
            "outer",
            vec![
                PathSegment::Text("first".into()),
                PathSegment::Node(leaf.clone()),
                PathSegment::Text("tail".into()),
            ],
            0,
        );
        let simple = node_key("p", vec![PathSegment::Text("x".into())], 0);
        assert_eq!(
            node_display_text(&simple, None).expect("frozen"),
            r#"p:["x",]:0"#
        );
        assert_eq!(
            node_display_text(&assumption(), None).expect("nested frozen"),
            r#"owner:["clause",node(child:["μ",]:0),]:3"#
        );
        let cancel = Cancel::new();
        for node in [&simple, &leaf, &root] {
            let expected = display(node);
            assert_eq!(
                node_display_text(node, None).expect("source spelling"),
                expected
            );
            let (_bounds, owner, mut budget) = native(1_000_000, &cancel);
            assert_eq!(
                node_display_text(node, Some(&mut budget)).expect("native spelling"),
                expected
            );
            assert_eq!(owner.live(), 0, "the scratch lease ends with the spelling");
        }
        // A frame must be admitted before even the first output byte; output
        // formatting cannot conceal the traversal's private storage.
        let (_bounds, _owner, mut budget) = native(0, &cancel);
        let scope = Scope::new(Some(&mut budget), locus()).expect("scope");
        let mut projection = DisplayProjection {
            output: Output {
                scope: &scope,
                bytes: Vec::new(),
            },
            ordinals: Vec::new(),
            package: false,
        };
        assert!(projection.begin_object().is_err());
        assert!(projection.ordinals.is_empty());
        assert!(projection.output.bytes.is_empty());
        assert!(matches!(
            scope.finish(Ok(())),
            Err(KeyBuildRefusal::Stopped {
                stop: Stop::Physical(PhysicalStop::WorkspaceLimit { .. }),
                ..
            })
        ));
        let frame = std::mem::size_of::<u64>() as u64;
        let (_bounds, _owner, mut budget) = native(frame, &cancel);
        let scope = Scope::new(Some(&mut budget), locus()).expect("scope");
        let mut projection = DisplayProjection {
            output: Output {
                scope: &scope,
                bytes: Vec::new(),
            },
            ordinals: Vec::new(),
            package: false,
        };
        projection.begin_object().expect("exact one frame");
        assert!(projection.output.write_bytes(b"p").is_err());
        assert!(projection.output.bytes.is_empty());
    }

    /// Trace: FR-1044-AC-10, FR-251-AC-49
    #[test]
    fn canonical_projection_matches_frozen_subject_and_constraint_bytes() {
        assert_eq!(
            subject_text("lib using \"model\"\nα").expect("quoted identity"),
            r#"{"identity":"lib using \"model\"\nα","initial_states":[],"proof_bounds":[],"universes":[]}"#
        );
        assert_eq!(
            subject_text("library using model").expect("closed subject"),
            r#"{"identity":"library using model","initial_states":[],"proof_bounds":[],"universes":[]}"#
        );
        let weak = FairnessConstraint::new(
            FairnessKind::Weak,
            FairnessOperation::new(effective("model", "T"), "send".into()),
            FairnessGranularity::Each,
        );
        assert_eq!(
            fairness_key(&weak).expect("constraint").canonical(),
            r#"{"granularity":"each","kind":"weak","operation":{"declaring_type":{"original":{"node":"T","package":"model"},"owner_effective_type":null},"name":"send"}}"#
        );
    }

    /// Trace: FR-1044-AC-10, FR-251-AC-49
    #[test]
    fn native_keys_preserve_order_duplicates_and_stop_on_their_storage_owner() {
        let assumptions = [1_u64, 3];
        let constraints = constraints();
        let project = |budget: &mut NativeJoinBudget| {
            let fairness = fairness_keys_with_budget(&constraints, budget)?;
            item_key(input(&assumptions, fairness), Some(budget))
        };
        let cancel = Cancel::new();
        let (_bounds, owner, mut budget) = native(1_000_000, &cancel);
        let actual = project(&mut budget).expect("native full key");
        assert_eq!(owner.live(), 0, "the scratch leases end with the key");
        let mut source_fairness: Vec<_> = constraints
            .iter()
            .map(|c| FairnessKey::of(c).expect("source fairness"))
            .collect();
        source_fairness.sort();
        let temporal = actual.temporal.as_ref().expect("temporal key");
        assert_eq!(temporal.fairness, source_fairness);
        assert_eq!(
            temporal.fairness.len(),
            3,
            "equal entries retain source tie/dedup behavior"
        );
        assert_eq!(temporal.fairness[0], temporal.fairness[1]);
        assert_eq!(
            temporal.subject,
            r#"{"identity":"library using model","initial_states":[],"proof_bounds":[],"universes":[]}"#
        );
        let source =
            super::super::from_package::item_key_from_input(input(&assumptions, source_fairness))
                .expect("source common builder");
        assert_eq!(actual, source);
        // A storage owner too small for the key stops it with the kernel
        // storage stop at the key's locus, never a canonical or wire failure.
        let (_bounds, owner, mut short) = native(0, &cancel);
        let refusal = project(&mut short).expect_err("no storage for the key");
        assert!(
            matches!(
                &refusal,
                KeyBuildRefusal::Stopped {
                    stop: Stop::Physical(PhysicalStop::WorkspaceLimit { .. }),
                    locus,
                } if *locus == super::locus()
            ),
            "{refusal:?}"
        );
        assert_eq!(owner.live(), 0);
    }

    /// Trace: FR-251-AC-49
    #[test]
    fn a_cancelled_operation_stops_ordering_before_any_movement() {
        let assumptions = [1_u64, 3];
        let constraints = constraints();
        let fairness = constraints[..2]
            .iter()
            .map(|c| FairnessKey::of(c).expect("caller-owned canonical key"))
            .collect::<Vec<_>>();
        assert!(fairness[0] > fairness[1]);
        let cancel = Cancel::new();
        let (_bounds, owner, mut budget) = native(1_000_000, &cancel);
        cancel.cancel(CancelCause::Deadline);
        let refusal = item_key(input(&assumptions, fairness), Some(&mut budget))
            .expect_err("the deadline stops the key");
        assert!(
            matches!(
                refusal,
                KeyBuildRefusal::Stopped {
                    stop: Stop::Cancelled {
                        cause: CancelCause::Deadline
                    },
                    ..
                }
            ),
            "the stop keeps its cause"
        );
        assert_eq!(owner.live(), 0);
    }
}
