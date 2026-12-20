// SPDX-License-Identifier: AGPL-3.0-or-later
//! One place/v2 parser, plain or under the caller's bounds and storage.

use ix_trace_rs::implements;

use filament_canonical::{Limits, Node, NodeRef};

use super::{
    check_bytes, hex_digit, string, Admission, CodecReservation, DeclarationScope, IdentityError,
    PathEntry, PlaceIdentity, SlotIndex,
};

pub(super) trait Access {
    fn poll(&self) -> Result<(), IdentityError>;
    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), IdentityError>;
    fn copy(&self, text: &str) -> Result<String, IdentityError>;
    fn document(
        &self,
        bytes: &[u8],
        limits: Limits,
    ) -> Result<filament_canonical::Document, IdentityError>;
    fn encode(&self, identity: &PlaceIdentity, limits: Limits) -> Result<String, IdentityError>;
}

pub(super) struct Plain;
impl Access for Plain {
    fn poll(&self) -> Result<(), IdentityError> {
        Ok(())
    }
    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), IdentityError> {
        values.push(value);
        Ok(())
    }
    fn copy(&self, text: &str) -> Result<String, IdentityError> {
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

/// Cancellation polled and every temporary and output reserved against the
/// call's [`Admission`].
pub(super) struct Bounded<'r, 'a>(pub(super) &'r Admission<'a>);
impl Access for Bounded<'_, '_> {
    fn poll(&self) -> Result<(), IdentityError> {
        Ok(self.0.poll()?)
    }
    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), IdentityError> {
        if values.len() == values.capacity() {
            self.0.reserve_vec(values, 1)?;
        }
        values.push(value);
        Ok(())
    }
    fn copy(&self, text: &str) -> Result<String, IdentityError> {
        super::encoding::copy_text(text, self.0)
    }
    fn document(
        &self,
        bytes: &[u8],
        limits: Limits,
    ) -> Result<filament_canonical::Document, IdentityError> {
        Ok(filament_canonical::read_with_reservation(
            bytes,
            limits.max_bytes(),
            &mut CodecReservation(self.0),
        )?)
    }
    fn encode(&self, identity: &PlaceIdentity, limits: Limits) -> Result<String, IdentityError> {
        super::encoding::encode_prepared(identity, limits, self.0)
    }
}

pub(super) struct Decoder<A> {
    access: A,
}
impl<A: Access> Decoder<A> {
    pub(super) fn new(access: A) -> Self {
        Self { access }
    }
    pub(super) fn poll(&self) -> Result<(), IdentityError> {
        self.access.poll()
    }
    pub(super) fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), IdentityError> {
        self.access.push(values, value)
    }
    pub(super) fn copy(&self, text: &str) -> Result<String, IdentityError> {
        self.access.copy(text)
    }
    pub(super) fn equal(&self, left: &str, right: &str) -> Result<bool, IdentityError> {
        let (mut left, mut right) = (left.bytes(), right.bytes());
        loop {
            self.poll()?;
            match (left.next(), right.next()) {
                (Some(left), Some(right)) if left == right => {}
                (None, None) => return Ok(true),
                _ => return Ok(false),
            }
        }
    }

    #[implements("FR-230-AC-43", "FR-226-AC-13")]
    pub(super) fn decimal(&self, text: &str) -> Result<super::Decimal, IdentityError> {
        self.poll()?;
        if text.is_empty() || (text.len() > 1 && text.starts_with('0')) {
            return Err(IdentityError::Malformed);
        }
        for byte in text.bytes() {
            self.poll()?;
            if !byte.is_ascii_digit() {
                return Err(IdentityError::Malformed);
            }
        }
        self.copy(text).map(super::Decimal)
    }

    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    pub(super) fn string<'d>(&self, node: NodeRef<'d>) -> Result<&'d str, IdentityError> {
        self.poll()?;
        string(node)
    }

    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    pub(super) fn array<'d>(&self, node: NodeRef<'d>) -> Result<Vec<NodeRef<'d>>, IdentityError> {
        self.poll()?;
        match node.node() {
            Node::Array(items) => {
                let mut nodes = Vec::new();
                for node in items {
                    self.poll()?;
                    self.push(&mut nodes, node)?;
                }
                Ok(nodes)
            }
            _ => Err(IdentityError::Malformed),
        }
    }

    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    fn pieces<'s>(&self, text: &'s str) -> Result<Vec<&'s str>, IdentityError> {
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
            self.poll()?;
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
    ) -> Result<filament_canonical::Document, IdentityError> {
        let mut bytes = Vec::new();
        let mut digits = text.bytes();
        loop {
            self.poll()?;
            let Some(high) = digits.next() else {
                break;
            };
            self.poll()?;
            let low = digits.next().ok_or(IdentityError::Malformed)?;
            self.push(&mut bytes, (hex_digit(high)? << 4) | hex_digit(low)?)?;
        }
        self.access.document(&bytes, limits)
    }

    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    pub(super) fn decode(
        &self,
        text: &str,
        limits: Limits,
    ) -> Result<PlaceIdentity, IdentityError> {
        check_bytes(text.len(), limits)?;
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
        self.poll()?;
        let owner = self.copy(self.string(owner.root())?)?;
        let scope = DeclarationScope::read(scope.root(), self)?;
        for entry in self.array(path.root())? {
            self.poll()?;
            let entry = PathEntry::read(entry, self)?;
            self.push(&mut decoded_path, entry)?;
        }
        let mut decoded_indices = Vec::new();
        for index in self.array(indices.root())? {
            self.poll()?;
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
