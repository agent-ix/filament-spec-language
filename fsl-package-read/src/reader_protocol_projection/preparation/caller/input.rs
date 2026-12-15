// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lend the model invocation's existing preparation owner to the slot builder.
//! Index lookup and builder admission borrow it for one operation at a time.

use super::*;
use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::native_row;
use filament_contract_model::{
    CheckedTraversalBudget, CheckedTraversalCharge, CheckedTraversalFootprint, NativeJoinLocus,
    NativeJoinLocusSource,
};
use filament_exact::{Integer, NodeKeyConstructionError, Rational, Text, TextType};

const LOCUS: NativeJoinLocus = NativeJoinLocus {
    source: NativeJoinLocusSource::Package,
    form: "imported-clause-projection",
};

#[derive(Clone, Copy)]
struct Input<'a, 'input, 'budget>(&'a RefCell<&'input mut InputPreparation<'budget>>);

/// Diagnostic invocations retain their own kernel meter. Model invocations
/// use the native Rational factory and ordinary checked Text scalar limits.
pub(crate) trait LiteralOwner {
    fn rational(
        &mut self,
        numerator: &Integer,
        denominator: &Integer,
        caller: &dyn ReaderProvision,
    ) -> Result<Option<Rational>, AdmissionStopped>;
    fn text(
        &mut self,
        value: &str,
        ty: &TextType,
        caller: &dyn ReaderProvision,
    ) -> Result<Text, AdmissionStopped>;
}

impl LiteralOwner for &mut Meter {
    #[implements("FR-226-AC-17")]
    fn rational(
        &mut self,
        numerator: &Integer,
        denominator: &Integer,
        caller: &dyn ReaderProvision,
    ) -> Result<Option<Rational>, AdmissionStopped> {
        super::super::rational::construct(numerator, denominator, self, caller)
    }

    #[implements("FR-226-AC-13")]
    fn text(
        &mut self,
        value: &str,
        ty: &TextType,
        caller: &dyn ReaderProvision,
    ) -> Result<Text, AdmissionStopped> {
        super::super::text::construct(value, ty, self, caller)
    }
}

impl LiteralOwner for Input<'_, '_, '_> {
    #[implements("FR-940-AC-85")]
    fn rational(
        &mut self,
        numerator: &Integer,
        denominator: &Integer,
        caller: &dyn ReaderProvision,
    ) -> Result<Option<Rational>, AdmissionStopped> {
        self.0
            .borrow_mut()
            .rational(numerator, denominator)
            .map_err(|failure| {
                let codec = match failure {
                    InputPreparationFailure::Codec(original) => original,
                    // first_stop on this same owner retains the actual refusal.
                    InputPreparationFailure::Stop(_) | InputPreparationFailure::Graph(_) => {
                        WireGraphPreparationError::Denied
                    }
                };
                caller.fail(codec.into())
            })
    }

    #[implements("FR-940-AC-85")]
    fn text(
        &mut self,
        value: &str,
        ty: &TextType,
        caller: &dyn ReaderProvision,
    ) -> Result<Text, AdmissionStopped> {
        super::super::text::construct(value, ty, &mut super::super::text::literal_meter(), caller)
    }
}

#[implements("FR-940-AC-85")]
pub(crate) fn with_input<T>(
    context: &RefCell<&mut InputPreparation<'_>>,
    project: impl FnOnce(&dyn ReaderProvision) -> Result<T, BareProtocolPreparationError>,
) -> Result<T, BareProtocolPreparationError> {
    let mut input = Input(context);
    let caller = PreparationCaller {
        meter: RefCell::new(input),
        budget: RefCell::new(&mut input),
        failure: RefCell::new(None),
    };
    preparation_finish(&caller, project(&caller))
}

impl IntegerDecimalBudget for Input<'_, '_, '_> {
    #[implements("FR-940-AC-85")]
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.0
            .borrow_mut()
            .charge(CheckedTraversalCharge::Work {
                units: units.into(),
                locus: LOCUS,
            })
            .map_err(|_| ReservationDenied)
    }
}

impl Reservation for Input<'_, '_, '_> {
    #[implements("FR-940-AC-85")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0
            .borrow_mut()
            .charge(CheckedTraversalCharge::Storage {
                footprint: CheckedTraversalFootprint {
                    logical_units: bytes as u128,
                    owned_bytes: bytes as u128,
                },
                locus: LOCUS,
            })
            .map_err(|_| ReservationDenied)
    }
}

impl DiagnosticPreparationBudget for Input<'_, '_, '_> {
    #[implements("FR-940-AC-85")]
    fn permit_allocation(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0
            .borrow_mut()
            .charge(CheckedTraversalCharge::AllocationReservation {
                bytes,
                locus: LOCUS,
            })
            .map_err(|_| ReservationDenied)
    }

    // The reader builds expression nodes from checked terms. It has no
    // runtime-value or reference-copy owner and cannot authorize those copies.
    fn retain_value_input(&mut self, _: &filament_exact::Value) -> Result<(), ReservationDenied> {
        Err(ReservationDenied)
    }

    fn retain_reference_input(
        &mut self,
        _: &filament_exact::ObjectReference,
    ) -> Result<(), ReservationDenied> {
        Err(ReservationDenied)
    }

    #[implements("FR-940-AC-85")]
    fn retain_enum_members_input(
        &mut self,
        _: &filament_semantic_value::enumeration::EnumMemberIndex,
    ) -> Result<(), ReservationDenied> {
        // Shared index retained in the package. The builder separately pays
        // for its outgoing Arc handle, with no second copy of the entries.
        self.work(1)
    }

    #[implements("FR-940-AC-85")]
    fn retain_node_input(&mut self, _: &NodeKey) -> Result<(), ReservationDenied> {
        // The existing structural key and its backing remain in the index.
        self.work(1)
    }

    #[implements("FR-940-AC-85")]
    fn retain_type_input(&mut self, ty: &ValueType) -> Result<(), ReservationDenied> {
        native_row::value_type(&mut **self.0.borrow_mut(), LOCUS, ty).map_err(|_| ReservationDenied)
    }

    #[implements("FR-940-AC-85")]
    fn retain_unit_input(&mut self, unit: &UnitId) -> Result<(), ReservationDenied> {
        native_row::unit(&mut **self.0.borrow_mut(), LOCUS, unit).map_err(|_| ReservationDenied)
    }

    #[implements("FR-940-AC-85")]
    fn retain_effective_input(&mut self, identity: &EffectiveId) -> Result<(), ReservationDenied> {
        native_row::effective(&mut **self.0.borrow_mut(), LOCUS, identity)
            .map_err(|_| ReservationDenied)
    }

    #[implements("FR-940-AC-85")]
    fn construct_type_input(
        &mut self,
        build: &mut dyn FnMut(
            &mut dyn DiagnosticPreparationBudget,
        ) -> Result<ValueType, ReservationDenied>,
    ) -> Result<ValueType, ReservationDenied> {
        self.work(1)?;
        build(self)
    }

    #[implements("FR-940-AC-85")]
    fn construct_node_input(
        &mut self,
        build: &mut dyn FnMut(
            &mut dyn FnMut(usize) -> Result<(), ReservationDenied>,
        )
            -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>>,
    ) -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>> {
        build(&mut |bytes| self.permit_allocation(bytes))
    }
}
