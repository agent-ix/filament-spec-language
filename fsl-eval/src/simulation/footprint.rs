// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-155 "Outputs": the locations a transition reads and writes, its
//! footprint, and the independence of two transitions that follows from
//! footprints that do not meet.
//!
//! The derivation of a model transition's footprint and its enforcement are
//! [`model`](super::model)'s; this module holds the vocabulary the engine
//! shares with every system that offers partial-order reduction.

use ix_trace_rs::implements;
use std::collections::BTreeSet;

use filament_checked::key::DeclarationKey;
use filament_exact::ObjectReference;

use crate::simulation::protocol::ProtocolLocation;

/// One location: a model location (FSpec FR-383 "Locations"), or a
/// protocol location (ADR-027 §5).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Location {
    /// A field of one object.
    Field {
        /// The object.
        object: ObjectReference,
        /// The field's declaration key.
        field: DeclarationKey,
    },
    /// The field on any object.
    AnyField {
        /// The field's declaration key.
        field: DeclarationKey,
    },
    /// Whether one object is a member of a population.
    Membership {
        /// The population's declaration key.
        population: DeclarationKey,
        /// The object.
        object: ObjectReference,
    },
    /// Whether any object is a member of a population.
    AnyMembership {
        /// The population's declaration key.
        population: DeclarationKey,
    },
    /// A location of a protocol state (ADR-027 §5, FR-216).
    Protocol(ProtocolLocation),
}

impl Location {
    /// Visit the native node roots this exact location retains. The caller
    /// owns traversal/list admission; this view copies no key and derives no
    /// identity. Nested message/race locations need no temporary worklist.
    pub(crate) fn visit_nodes<'location, E>(
        &'location self,
        mut visit: impl FnMut(&'location filament_exact::NodeKey) -> Result<(), E>,
    ) -> Result<(), E> {
        let mut location = self;
        loop {
            match location {
                Self::Field { object, .. } | Self::Membership { object, .. } => {
                    return visit(object.universe().root_type())
                }
                Self::AnyField { .. } | Self::AnyMembership { .. } => return Ok(()),
                Self::Protocol(protocol) => match protocol {
                    crate::simulation::protocol::ProtocolLocation::Messages(inner)
                    | crate::simulation::protocol::ProtocolLocation::Race(inner) => {
                        location = inner
                    }
                    crate::simulation::protocol::ProtocolLocation::Control(_)
                    | crate::simulation::protocol::ProtocolLocation::Subtree(_)
                    | crate::simulation::protocol::ProtocolLocation::Instance(_)
                    | crate::simulation::protocol::ProtocolLocation::Branch { .. }
                    | crate::simulation::protocol::ProtocolLocation::Binder { .. }
                    | crate::simulation::protocol::ProtocolLocation::Buffer(_)
                    | crate::simulation::protocol::ProtocolLocation::View(_)
                    | crate::simulation::protocol::ProtocolLocation::ScView
                    | crate::simulation::protocol::ProtocolLocation::ScGraph
                    | crate::simulation::protocol::ProtocolLocation::Queue { .. }
                    | crate::simulation::protocol::ProtocolLocation::Registrations { .. }
                    | crate::simulation::protocol::ProtocolLocation::Registration { .. }
                    | crate::simulation::protocol::ProtocolLocation::Role { .. }
                    | crate::simulation::protocol::ProtocolLocation::LiveInstances
                    | crate::simulation::protocol::ProtocolLocation::Global => return Ok(()),
                },
            }
        }
    }

    /// Admit the original native comparisons before Eq, Ord or affects.
    /// This inspects borrowed identity components; it neither computes a
    /// comparison nor copies/reconstructs a location. The complete component
    /// bound covers native short-circuit ordering and both subtree-prefix
    /// checks without relying on a previous comparison's allowance.
    #[implements("FR-155-AC-1", "FR-226-AC-13")]
    pub(crate) fn admit_comparisons<
        B: fsl_semantics::source::footprint::FootprintBudget + ?Sized,
    >(
        &self,
        other: &Self,
        count: usize,
        budget: &mut B,
    ) -> Result<(), fsl_semantics::source::footprint::FootprintDerivationError> {
        if count == 0 {
            return Ok(());
        }
        admit_location(self, count, budget)?;
        admit_location(other, count, budget)
    }

    /// Whether a write to this location can change what a read of `read`
    /// observes, by the cells each location stands for. A written membership
    /// (a creation or a deletion) changes the membership cell and every field
    /// cell of its object, so it meets both. A written field changes only its
    /// own field cell and never whether an object is a member, so a field
    /// location written does not meet a membership location read.
    pub fn affects(&self, read: &Self) -> bool {
        let field_write = matches!(self, Self::Field { .. } | Self::AnyField { .. });
        let membership_read = matches!(read, Self::Membership { .. } | Self::AnyMembership { .. });
        !(field_write && membership_read) && self.meets(read)
    }

    /// Whether the two locations share a cell of the state.
    ///
    /// Two field locations meet when they name the same field and, for two
    /// resolved objects, the same object. Two membership locations meet when
    /// they name the same population and, for two resolved objects, the same
    /// object. A membership meets a field of the object it is about. A
    /// location does not carry the member type of its population, so a
    /// membership of an unresolved object, or of any object, is taken to meet
    /// every field location that does not name a different object: a
    /// dependence the member types would exclude is kept, never an
    /// independence they would deny. The cost is precision: a creation or a
    /// deletion of any object depends on every transition that reads or
    /// writes a field, even of an unrelated type.
    ///
    /// A protocol location meets only a protocol location, as
    /// [`ProtocolLocation::meets`] states.
    pub fn meets(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Protocol(ProtocolLocation::Global), _)
            | (_, Self::Protocol(ProtocolLocation::Global)) => true,
            (Self::Protocol(location), Self::Protocol(other)) => location.meets(other),
            (Self::Protocol(_), _) | (_, Self::Protocol(_)) => false,
            (
                Self::Field { object, field },
                Self::Field {
                    object: other_object,
                    field: other_field,
                },
            ) => object == other_object && field == other_field,
            (Self::Field { field, .. }, Self::AnyField { field: other_field })
            | (
                Self::AnyField { field },
                Self::Field {
                    field: other_field, ..
                },
            )
            | (Self::AnyField { field }, Self::AnyField { field: other_field }) => {
                field == other_field
            }
            (
                Self::Membership { population, object },
                Self::Membership {
                    population: other_population,
                    object: other_object,
                },
            ) => population == other_population && object == other_object,
            (Self::Membership { population, .. }, Self::AnyMembership { population: other })
            | (
                Self::AnyMembership { population },
                Self::Membership {
                    population: other, ..
                },
            )
            | (Self::AnyMembership { population }, Self::AnyMembership { population: other }) => {
                population == other
            }
            (Self::Membership { object, .. }, Self::Field { object: holder, .. })
            | (Self::Field { object: holder, .. }, Self::Membership { object, .. }) => {
                object == holder
            }
            (Self::Membership { .. }, Self::AnyField { .. })
            | (Self::AnyField { .. }, Self::Membership { .. })
            | (Self::AnyMembership { .. }, Self::Field { .. } | Self::AnyField { .. })
            | (Self::Field { .. } | Self::AnyField { .. }, Self::AnyMembership { .. }) => true,
        }
    }
}

/// Work on fixed discriminants and the actual initialized text lengths.
/// Overflow is a typed size failure, never an invented budget denial.
#[implements("FR-226-AC-13")]
fn comparison_work<B: fsl_semantics::source::footprint::FootprintBudget + ?Sized>(
    budget: &mut B,
    units: usize,
    count: usize,
) -> Result<(), fsl_semantics::source::footprint::FootprintDerivationError> {
    use fsl_semantics::source::footprint::FootprintDerivationError;
    let work = units
        .checked_mul(count)
        .and_then(|n| u64::try_from(n).ok())
        .ok_or(FootprintDerivationError::SizeOverflow)?;
    budget
        .work(work)
        .map_err(|_| FootprintDerivationError::Denied)
}

#[implements("FR-226-AC-13")]
fn comparison_text<B: fsl_semantics::source::footprint::FootprintBudget + ?Sized>(
    budget: &mut B,
    text: &str,
    count: usize,
) -> Result<(), fsl_semantics::source::footprint::FootprintDerivationError> {
    comparison_work(budget, 1, count)?;
    comparison_work(budget, text.len(), count)
}

#[implements("FR-226-AC-13")]
fn comparison_path<B: fsl_semantics::source::footprint::FootprintBudget + ?Sized>(
    budget: &mut B,
    path: &crate::simulation::protocol::ThreadPath,
    count: usize,
) -> Result<(), fsl_semantics::source::footprint::FootprintDerivationError> {
    use crate::simulation::protocol::PathStep;
    comparison_work(budget, 2, count)?;
    for step in &path.steps {
        comparison_work(budget, 2, count)?;
        match step {
            PathStep::Branch { node, branch, .. } => {
                comparison_text(budget, node, count)?;
                comparison_text(budget, branch, count)?;
            }
            PathStep::Compensation { template, .. } => comparison_text(budget, template, count)?,
        }
    }
    Ok(())
}

#[implements("FR-226-AC-13")]
fn comparison_declaration<B: fsl_semantics::source::footprint::FootprintBudget + ?Sized>(
    budget: &mut B,
    key: &DeclarationKey,
    count: usize,
) -> Result<(), fsl_semantics::source::footprint::FootprintDerivationError> {
    comparison_text(budget, &key.package, count)?;
    comparison_text(budget, &key.node, count)
}

#[implements("FR-226-AC-13")]
fn comparison_object<B: fsl_semantics::source::footprint::FootprintBudget + ?Sized>(
    budget: &mut B,
    object: &ObjectReference,
    count: usize,
) -> Result<(), fsl_semantics::source::footprint::FootprintDerivationError> {
    use fsl_semantics::source::footprint::FootprintDerivationError;
    let root = object.universe().root_type();
    // This sole original owner walk admits a complete native node comparison
    // bound; using the same borrowed root on both sides covers either side's
    // native traversal. No structural identity is implemented here.
    budget
        .admit_node_comparisons(root, root, count)
        .map_err(|_| FootprintDerivationError::Denied)?;
    for part in object.object_type().owner_chain() {
        comparison_work(budget, 1, count)?;
        comparison_text(budget, part.package(), count)?;
        comparison_text(budget, part.node(), count)?;
    }
    comparison_text(budget, object.object().as_str(), count)
}

#[implements("FR-226-AC-13")]
fn admit_location<B: fsl_semantics::source::footprint::FootprintBudget + ?Sized>(
    mut location: &Location,
    count: usize,
    budget: &mut B,
) -> Result<(), fsl_semantics::source::footprint::FootprintDerivationError> {
    use crate::simulation::protocol::ProtocolLocation;
    // Messages/Race contain just one nested Location, so a borrowed cursor
    // visits arbitrarily deep native locations without a pending list.
    loop {
        comparison_work(budget, 1, count)?;
        match location {
            Location::Field { object, field } => {
                comparison_object(budget, object, count)?;
                return comparison_declaration(budget, field, count);
            }
            Location::AnyField { field } => return comparison_declaration(budget, field, count),
            Location::Membership { population, object } => {
                comparison_declaration(budget, population, count)?;
                return comparison_object(budget, object, count);
            }
            Location::AnyMembership { population } => {
                return comparison_declaration(budget, population, count)
            }
            Location::Protocol(protocol) => {
                comparison_work(budget, 1, count)?;
                match protocol {
                    ProtocolLocation::Messages(inner) | ProtocolLocation::Race(inner) => {
                        location = inner;
                    }
                    ProtocolLocation::Control(path)
                    | ProtocolLocation::Subtree(path)
                    | ProtocolLocation::Buffer(path)
                    | ProtocolLocation::View(path) => {
                        return comparison_path(budget, path, count);
                    }
                    ProtocolLocation::Instance(instance) => {
                        comparison_path(budget, &instance.parent, count)?;
                        comparison_work(budget, 1, count)?;
                        return comparison_text(budget, &instance.node, count);
                    }
                    ProtocolLocation::Branch { instance, label } => {
                        comparison_path(budget, &instance.parent, count)?;
                        comparison_work(budget, 1, count)?;
                        comparison_text(budget, &instance.node, count)?;
                        return comparison_text(budget, label, count);
                    }
                    ProtocolLocation::Binder { node, thread } => {
                        comparison_text(budget, node, count)?;
                        return comparison_path(budget, thread, count);
                    }
                    ProtocolLocation::Queue { channel, .. } => {
                        comparison_work(budget, 1, count)?;
                        return comparison_text(budget, channel, count);
                    }
                    ProtocolLocation::Registrations { template, .. } => {
                        comparison_work(budget, 1, count)?;
                        return comparison_text(budget, template, count);
                    }
                    ProtocolLocation::Registration { key, .. } => {
                        comparison_work(budget, 2, count)?;
                        comparison_path(budget, &key.thread, count)?;
                        return comparison_text(budget, &key.template, count);
                    }
                    ProtocolLocation::Role { role, .. } => {
                        comparison_work(budget, 1, count)?;
                        return comparison_text(budget, role, count);
                    }
                    ProtocolLocation::ScView
                    | ProtocolLocation::ScGraph
                    | ProtocolLocation::LiveInstances
                    | ProtocolLocation::Global => return Ok(()),
                }
            }
        }
    }
}

/// The same original native ObjectReference component admission used by
/// Location comparisons, for universe ordering before native Eq/Ord.
pub(crate) fn admit_object_comparisons<
    B: fsl_semantics::source::footprint::FootprintBudget + ?Sized,
>(
    left: &ObjectReference,
    right: &ObjectReference,
    count: usize,
    budget: &mut B,
) -> Result<(), fsl_semantics::source::footprint::FootprintDerivationError> {
    if count == 0 {
        return Ok(());
    }
    comparison_object(budget, left, count)?;
    comparison_object(budget, right, count)
}

/// What one transition reads, writes and needs to be enabled.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Footprint {
    /// `R(t)`: the locations the transition's enabledness and post-state
    /// read.
    pub reads: BTreeSet<Location>,
    /// `W(t)`: the locations the transition's frame lets it write.
    pub writes: BTreeSet<Location>,
    /// The locations the transition's enabledness reads: all of `reads` for a
    /// model transition.
    pub enabling: BTreeSet<Location>,
}

/// Whether some location of `writes` affects some location of `reads`.
pub fn any_affects(writes: &BTreeSet<Location>, reads: &BTreeSet<Location>) -> bool {
    writes
        .iter()
        .any(|written| reads.iter().any(|read| written.affects(read)))
}

/// Whether some location of `left` meets some location of `right`.
fn any_meet(left: &BTreeSet<Location>, right: &BTreeSet<Location>) -> bool {
    left.iter()
        .any(|written| right.iter().any(|other| written.meets(other)))
}

/// Whether `t` and `u` are independent (FR-155 "Independence"): neither
/// writes a location the other reads or writes.
pub fn independent(t: &Footprint, u: &Footprint) -> bool {
    !(any_affects(&t.writes, &u.reads)
        || any_meet(&t.writes, &u.writes)
        || any_affects(&u.writes, &t.reads))
}

#[cfg(test)]
mod funded_location_tests {
    use super::*;
    use filament_exact::{
        Cancel, Charge, ChargePoint, Integer, IntegerDecimalBudget, ObjectId, Reservation,
        ReservationDenied, ScalarLimits, UniverseId,
    };
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
    use fsl_foundation::diagnostic::DiagnosticFrameError;
    use fsl_semantics::source::footprint::{FootprintBudget, FootprintDerivationError};
    use ix_trace_rs::trace;

    struct Admission<'a> {
        owner: &'a DiagnosticBudget,
        first: Option<DiagnosticFrameError>,
    }

    impl Admission<'_> {
        fn accept(
            &mut self,
            result: Result<(), DiagnosticFrameError>,
        ) -> Result<(), ReservationDenied> {
            if self.first.is_some() {
                return Err(ReservationDenied);
            }
            match result {
                Ok(()) => Ok(()),
                Err(original) => {
                    self.first = Some(original);
                    Err(ReservationDenied)
                }
            }
        }
    }
    impl IntegerDecimalBudget for Admission<'_> {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            if self.first.is_some() {
                return Err(ReservationDenied);
            }
            self.accept(
                self.owner
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)))
                    .map_err(DiagnosticFrameError::Budget),
            )
        }
    }
    impl Reservation for Admission<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            if self.first.is_some() {
                return Err(ReservationDenied);
            }
            let bytes = u64::try_from(bytes).expect("native fixture reservation");
            self.accept(
                self.owner
                    .retain(bytes)
                    .map_err(DiagnosticFrameError::Budget),
            )
        }
    }
    impl FootprintBudget for Admission<'_> {
        fn admit_node_comparisons(
            &mut self,
            left: &filament_exact::NodeKey,
            right: &filament_exact::NodeKey,
            count: usize,
        ) -> Result<(), ReservationDenied> {
            if self.first.is_some() {
                return Err(ReservationDenied);
            }
            let result = (|| {
                let left = crate::value::native_frame_key_work(left, self.owner)?;
                let right = crate::value::native_frame_key_work(right, self.owner)?;
                let work = left
                    .checked_add(right)
                    .and_then(|n| n.checked_mul(count))
                    .and_then(|n| u64::try_from(n).ok())
                    .ok_or(DiagnosticFrameError::SizeOverflow)?;
                self.owner
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(work)))
                    .map_err(DiagnosticFrameError::Budget)
            })();
            self.accept(result)
        }
    }

    fn limits(work: u64) -> ScalarLimits {
        ScalarLimits {
            integer_bits: 4096,
            decimal_digits: 4096,
            scale_expansion: 4096,
            text_input_bytes: 4096,
            projection_bytes: 4096,
            text_scalars: 4096,
            normalized_scalars: 4096,
            unit_edges: 4096,
            value_occurrences: 4096,
            work_units: work,
            result_units: 4096,
        }
    }

    fn object(name: &str) -> ObjectReference {
        let node =
            fsl_semantics::model::key::model_node_key("test/location", "type", "object", "Holder")
                .unwrap();
        ObjectReference::new(
            UniverseId::new(node),
            filament_exact::EffectiveId::new(
                None,
                filament_exact::OriginalDeclarationKey::new("test/location", "Holder"),
            ),
            ObjectId::new(name).unwrap(),
        )
    }

    /// This is original native carrier/policy evidence, not a produced H frame.
    #[trace("FR-155-AC-1", "FR-155-AC-5", "FR-226-AC-13")]
    #[test]
    fn location_comparison_admission_keeps_native_equality_and_asymmetric_affects() {
        use crate::simulation::protocol::{ProtocolLocation, ThreadPath};
        let declaration = DeclarationKey {
            package: "test/location".into(),
            node: "Holder/value".into(),
        };
        let population = DeclarationKey {
            package: "test/location".into(),
            node: "holders".into(),
        };
        let a = Location::Field {
            object: object("a"),
            field: declaration.clone(),
        };
        let b = Location::Field {
            object: object("b"),
            field: declaration.clone(),
        };
        let membership = Location::Membership {
            population,
            object: object("a"),
        };
        let any = Location::AnyField { field: declaration };
        let path = ThreadPath::root(9).child("Fork", "Left", u64::MAX);
        let control = Location::Protocol(ProtocolLocation::Control(path.clone()));
        let subtree = Location::Protocol(ProtocolLocation::Subtree(ThreadPath::root(9)));
        let binder = Location::Protocol(ProtocolLocation::Binder {
            node: "read".into(),
            thread: path,
        });
        let cases = [
            (&a, &a, true, true),
            (&a, &b, false, false),
            (&a, &membership, false, false),
            (&membership, &a, false, true),
            (&any, &b, false, true),
            (&subtree, &control, false, true),
            (&control, &binder, false, true),
        ];
        let mut native_roots = Vec::new();
        a.visit_nodes(|node| {
            native_roots.push(node);
            Ok::<(), ()>(())
        })
        .unwrap();
        assert_eq!(native_roots.len(), 1);
        let Location::Field { object, .. } = &a else {
            panic!("native field fixture");
        };
        assert!(std::ptr::eq(native_roots[0], object.universe().root_type()));
        assert_eq!(
            a.visit_nodes(|_| Err::<(), _>("original visitor denial")),
            Err("original visitor denial")
        );
        let mut none = 0;
        for location in [&any, &control, &subtree, &binder] {
            location
                .visit_nodes(|_| {
                    none += 1;
                    Ok::<(), ()>(())
                })
                .unwrap();
        }
        assert_eq!(none, 0);
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(1_000_000, limits(1_000_000), &request);
        let mut budget = Admission {
            owner: &owner,
            first: None,
        };
        for (left, right, equal, affects) in cases {
            left.admit_comparisons(right, 1, &mut budget).unwrap();
            assert_eq!(left == right, equal);
            // It is a separate actual native comparison, so admit it again.
            left.admit_comparisons(right, 1, &mut budget).unwrap();
            assert_eq!(left.affects(right), affects);
        }
        assert!(budget.first.is_none());
    }

    #[trace("FR-226-AC-13", "FR-155-AC-4")]
    #[test]
    fn location_comparison_work_stops_before_native_comparison_at_zero_and_n_minus_one() {
        use crate::simulation::protocol::ProtocolLocation;
        let field = DeclarationKey {
            package: "test/location".into(),
            node: "Holder/value".repeat(32),
        };
        let mut left = Location::Field {
            object: object("a"),
            field,
        };
        for _ in 0..128 {
            left = Location::Protocol(ProtocolLocation::Messages(Box::new(left)));
        }
        let mut native_roots = Vec::new();
        left.visit_nodes(|node| {
            native_roots.push(node);
            Ok::<(), ()>(())
        })
        .unwrap();
        assert_eq!(
            native_roots.len(),
            1,
            "nested native message location keeps its actual object root"
        );
        let right = left.clone();
        let run = |bound| {
            let request = Cancel::new();
            let owner = DiagnosticBudget::new(1_000_000, limits(bound), &request);
            let mut budget = Admission {
                owner: &owner,
                first: None,
            };
            let admitted = left.admit_comparisons(&right, 1, &mut budget);
            let compared = admitted.as_ref().ok().map(|()| left == right);
            (admitted, compared, owner.usage(), budget.first)
        };
        let (_, compared, usage, stop) = run(1_000_000);
        assert_eq!(compared, Some(true));
        assert!(stop.is_none());
        assert!(usage.work_units > 0);
        for bound in [
            0,
            usage.work_units - 1,
            usage.work_units,
            usage.work_units + 1,
        ] {
            let (admitted, compared, used, stop) = run(bound);
            if bound < usage.work_units {
                assert!(matches!(admitted, Err(FootprintDerivationError::Denied)));
                assert_eq!(compared, None, "no native comparison follows the refusal");
                let Some(DiagnosticFrameError::Budget(BudgetStop::Accounting(original))) = stop
                else {
                    panic!("original diagnostic native work denial");
                };
                assert_eq!(original.limit, bound);
                assert!(used.work_units <= bound);
            } else {
                admitted.unwrap();
                assert_eq!(compared, Some(true));
                assert!(stop.is_none());
                assert_eq!(used, usage);
            }
        }
    }
}
