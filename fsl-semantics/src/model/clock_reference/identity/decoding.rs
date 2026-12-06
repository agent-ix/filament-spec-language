// SPDX-License-Identifier: AGPL-3.0-or-later
//! One original place/v2 parser with typed ordinary/preparation primitives.

use ix_trace_rs::implements;
use std::cell::RefCell;
use std::mem::size_of;

use filament_canonical::{
    Limits, Node, NodeRef, Reservation, ReservationDenied, ReservationRequest,
};
use fsl_foundation::budget::DiagnosticPreparationBudget;

use super::{
    check_bytes, hex_digit, string, DeclarationScope, IdentityError, PathEntry, PlaceIdentity,
    SlotIndex,
};
use crate::model::object_environment::ReferenceOriginProjectionError as PreparationError;

pub(super) trait Access {
    type Error: core::error::Error;
    fn work(&self, units: u64) -> Result<(), Self::Error>;
    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error>;
    fn copy(&self, text: &str) -> Result<String, Self::Error>;
    fn document(
        &self,
        bytes: &[u8],
        limits: Limits,
    ) -> Result<filament_canonical::Document, IdentityError<Self::Error>>;
    fn encode(
        &self,
        identity: &PlaceIdentity,
        limits: Limits,
    ) -> Result<String, IdentityError<Self::Error>>;
}

pub(super) struct Plain;
impl Access for Plain {
    type Error = core::convert::Infallible;
    fn work(&self, _: u64) -> Result<(), Self::Error> {
        Ok(())
    }
    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error> {
        values.push(value);
        Ok(())
    }
    fn copy(&self, text: &str) -> Result<String, Self::Error> {
        Ok(text.to_owned())
    }
    fn document(
        &self,
        bytes: &[u8],
        limits: Limits,
    ) -> Result<filament_canonical::Document, IdentityError> {
        Ok(filament_canonical::read(bytes, limits.max_bytes())?)
    }
    fn encode(&self, identity: &PlaceIdentity, limits: Limits) -> Result<String, IdentityError> {
        identity.encode(limits)
    }
}

pub(super) struct Funded<'o, 'b, B: ?Sized>(pub(super) &'o RefCell<&'b mut B>);
impl<B: DiagnosticPreparationBudget + ?Sized> Access for Funded<'_, '_, B> {
    type Error = PreparationError;
    fn work(&self, units: u64) -> Result<(), Self::Error> {
        self.0
            .borrow_mut()
            .work(units)
            .map_err(|_| PreparationError::Denied)
    }
    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error> {
        self.0
            .borrow_mut()
            .reserve(size_of::<T>())
            .map_err(|_| PreparationError::Denied)?;
        if values.len() == values.capacity() {
            let requested = values
                .len()
                .checked_add(1)
                .and_then(|n| n.checked_mul(size_of::<T>()))
                .ok_or(PreparationError::SizeOverflow)?;
            self.0
                .borrow_mut()
                .permit_allocation(requested)
                .map_err(|_| PreparationError::Denied)?;
            values
                .try_reserve_exact(1)
                .map_err(|_| PreparationError::Allocation { requested })?;
        }
        values.push(value);
        Ok(())
    }
    fn copy(&self, text: &str) -> Result<String, Self::Error> {
        self.work(u64::try_from(text.len()).map_err(|_| PreparationError::SizeOverflow)?)?;
        self.0
            .borrow_mut()
            .reserve(text.len())
            .map_err(|_| PreparationError::Denied)?;
        let mut result = String::new();
        if !text.is_empty() {
            self.0
                .borrow_mut()
                .permit_allocation(text.len())
                .map_err(|_| PreparationError::Denied)?;
            result
                .try_reserve_exact(text.len())
                .map_err(|_| PreparationError::Allocation {
                    requested: text.len(),
                })?;
        }
        result.push_str(text);
        Ok(result)
    }
    fn document(
        &self,
        bytes: &[u8],
        limits: Limits,
    ) -> Result<filament_canonical::Document, IdentityError<Self::Error>> {
        Ok(filament_canonical::read_with_reservation(
            bytes,
            limits.max_bytes(),
            &mut Native(self.0),
        )?)
    }
    fn encode(
        &self,
        identity: &PlaceIdentity,
        limits: Limits,
    ) -> Result<String, IdentityError<Self::Error>> {
        super::encoding::encode_prepared(identity, limits, self.0).map_err(IdentityError::prepare)
    }
}

pub(super) struct Decoder<A> {
    access: A,
}
impl<A: Access> Decoder<A> {
    pub(super) fn new(access: A) -> Self {
        Self { access }
    }
    pub(super) fn work(&self, units: u64) -> Result<(), IdentityError<A::Error>> {
        self.access.work(units).map_err(IdentityError::Preparation)
    }
    pub(super) fn push<T>(
        &self,
        values: &mut Vec<T>,
        value: T,
    ) -> Result<(), IdentityError<A::Error>> {
        self.access
            .push(values, value)
            .map_err(IdentityError::Preparation)
    }
    pub(super) fn copy(&self, text: &str) -> Result<String, IdentityError<A::Error>> {
        self.access.copy(text).map_err(IdentityError::Preparation)
    }
    pub(super) fn equal(&self, left: &str, right: &str) -> Result<bool, IdentityError<A::Error>> {
        let (mut left, mut right) = (left.bytes(), right.bytes());
        loop {
            self.work(1)?;
            match (left.next(), right.next()) {
                (Some(left), Some(right)) if left == right => {}
                (None, None) => return Ok(true),
                _ => return Ok(false),
            }
        }
    }

    #[implements("FR-230-AC-43", "FR-226-AC-13")]
    pub(super) fn decimal(&self, text: &str) -> Result<super::Decimal, IdentityError<A::Error>> {
        self.work(1)?;
        if text.is_empty() || (text.len() > 1 && text.starts_with('0')) {
            return Err(IdentityError::Malformed);
        }
        for byte in text.bytes() {
            self.work(1)?;
            if !byte.is_ascii_digit() {
                return Err(IdentityError::Malformed);
            }
        }
        self.copy(text).map(super::Decimal)
    }

    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    pub(super) fn string<'d>(&self, node: NodeRef<'d>) -> Result<&'d str, IdentityError<A::Error>> {
        self.work(1)?;
        string(node).map_err(IdentityError::prepare)
    }

    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    pub(super) fn array<'d>(
        &self,
        node: NodeRef<'d>,
    ) -> Result<Vec<NodeRef<'d>>, IdentityError<A::Error>> {
        self.work(1)?;
        match node.node() {
            Node::Array(items) => {
                let mut nodes = Vec::new();
                for node in items {
                    self.work(1)?;
                    self.push(&mut nodes, node)?;
                }
                Ok(nodes)
            }
            _ => Err(IdentityError::Malformed),
        }
    }

    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    fn pieces<'s>(&self, text: &'s str) -> Result<Vec<&'s str>, IdentityError<A::Error>> {
        let prefix = "place/v2/";
        let Some(start) = text.get(..prefix.len()) else {
            return Err(IdentityError::Malformed);
        };
        if !self.equal(start, prefix)? {
            return Err(IdentityError::Malformed);
        }
        let mut pieces = Vec::new();
        let mut start = prefix.len();
        for (position, byte) in text.bytes().enumerate().skip(prefix.len()) {
            self.work(1)?;
            if byte == b'/' {
                self.push(&mut pieces, &text[start..position])?;
                start = position + 1;
            }
        }
        self.push(&mut pieces, &text[start..])?;
        Ok(pieces)
    }

    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    fn component(
        &self,
        text: &str,
        limits: Limits,
    ) -> Result<filament_canonical::Document, IdentityError<A::Error>> {
        let mut bytes = Vec::new();
        let mut digits = text.bytes();
        loop {
            self.work(1)?;
            let Some(high) = digits.next() else {
                break;
            };
            self.work(1)?;
            let low = digits.next().ok_or(IdentityError::Malformed)?;
            self.push(
                &mut bytes,
                (hex_digit(high).map_err(IdentityError::prepare)? << 4)
                    | hex_digit(low).map_err(IdentityError::prepare)?,
            )?;
        }
        self.access.document(&bytes, limits)
    }

    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    pub(super) fn decode(
        &self,
        text: &str,
        limits: Limits,
    ) -> Result<PlaceIdentity, IdentityError<A::Error>> {
        check_bytes(text.len(), limits).map_err(IdentityError::prepare)?;
        let pieces = self.pieces(text)?;
        let [population, owner, scope, path, indices] = pieces.as_slice() else {
            return Err(IdentityError::Malformed);
        };
        let population = self.component(population, limits)?;
        let owner = self.component(owner, limits)?;
        let scope = self.component(scope, limits)?;
        let path = self.component(path, limits)?;
        let indices = self.component(indices, limits)?;
        let mut decoded_path = Vec::new();
        // Preserve the original field-construction order: P, K, S, T, J.
        let population = DeclarationScope::read(population.root(), self)?;
        self.work(1)?;
        let owner = self.copy(self.string(owner.root())?)?;
        let scope = DeclarationScope::read(scope.root(), self)?;
        for entry in self.array(path.root())? {
            self.work(1)?;
            let entry = PathEntry::read(entry, self)?;
            self.push(&mut decoded_path, entry)?;
        }
        let mut decoded_indices = Vec::new();
        for index in self.array(indices.root())? {
            self.work(1)?;
            let index = SlotIndex::read(index, self)?;
            self.push(&mut decoded_indices, index)?;
        }
        let identity = PlaceIdentity {
            population,
            owner,
            template: super::PlaceTemplate {
                scope,
                path: decoded_path,
            },
            indices: decoded_indices,
        };
        let encoded = self.access.encode(&identity, limits)?;
        if !self.equal(&encoded, text)? {
            return Err(IdentityError::Malformed);
        }
        Ok(identity)
    }
}

// This is the actual delivered canonical4045 event contract. Capacity is
// permission only; native work and initialized LEN go to their real units.
struct Native<'o, 'b, B: ?Sized>(&'o RefCell<&'b mut B>);
impl<B: DiagnosticPreparationBudget + ?Sized> Reservation for Native<'_, '_, B> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0
            .borrow_mut()
            .permit_allocation(bytes)
            .map_err(|_| ReservationDenied)
    }
    fn request(&mut self, request: ReservationRequest) -> Result<(), ReservationDenied> {
        match request {
            ReservationRequest::Capacity { bytes } => self.reserve(bytes),
            ReservationRequest::Work { units, .. } => {
                let units = u64::try_from(units).map_err(|_| ReservationDenied)?;
                self.0
                    .borrow_mut()
                    .work(units)
                    .map_err(|_| ReservationDenied)
            }
            ReservationRequest::Initialized { bytes, .. } => self
                .0
                .borrow_mut()
                .reserve(bytes)
                .map_err(|_| ReservationDenied),
            // Preserve the ORIGINAL native AdmissionDenied request for an
            // unrecognized future request rather than interpreting its units.
            _ => Err(ReservationDenied),
        }
    }
}
