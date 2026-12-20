// SPDX-License-Identifier: AGPL-3.0-or-later
//! The five-component place identity writer, plain or under the caller's
//! bounds and storage.

use ix_trace_rs::implements;
use std::fmt::Write as _;

use filament_canonical::{Encode, Error, Limits, Sink, Writer};

use super::{
    check_bytes, unrepresentable, Admission, CodecReservation, IdentityError, Indices, Path,
    PlaceIdentity,
};

#[implements("FR-230-AC-45", "FR-226-AC-13")]
pub(super) fn encode_prepared(
    identity: &PlaceIdentity,
    limits: Limits,
    admission: &Admission<'_>,
) -> Result<String, IdentityError> {
    encode(identity, limits, Some(admission))
}

#[implements("FR-226-AC-13")]
pub(super) fn position_prepared(
    position: usize,
    admission: &Admission<'_>,
) -> Result<String, IdentityError> {
    decimal(position, Some(admission))
}

pub(super) trait IdentityWriter {
    fn begin_array(&mut self) -> Result<(), Error>;
    fn end_array(&mut self) -> Result<(), Error>;
    fn string(&mut self, text: &str) -> Result<(), Error>;
    fn null(&mut self) -> Result<(), Error>;
}

pub(super) trait IdentityEncoding {
    fn write_identity<W: IdentityWriter>(&self, writer: &mut W) -> Result<(), Error>;
}

impl IdentityEncoding for str {
    fn write_identity<W: IdentityWriter>(&self, writer: &mut W) -> Result<(), Error> {
        writer.string(self)
    }
}

/// Poll the caller's cancellation, as the canonical codec sees it.
fn poll(admission: Option<&Admission<'_>>) -> Result<(), Error> {
    match admission {
        Some(admission) => admission.admit(admission.poll()),
        None => Ok(()),
    }
}

struct Canonical<'w, 's, 'a, 'b, S: Sink + ?Sized> {
    writer: &'w mut Writer<'s, S>,
    admission: Option<&'a Admission<'b>>,
}

impl<S: Sink + ?Sized> IdentityWriter for Canonical<'_, '_, '_, '_, S> {
    fn begin_array(&mut self) -> Result<(), Error> {
        poll(self.admission)?;
        self.writer.begin_array()
    }
    fn end_array(&mut self) -> Result<(), Error> {
        poll(self.admission)?;
        self.writer.end_array()
    }
    fn string(&mut self, text: &str) -> Result<(), Error> {
        poll(self.admission)?;
        self.writer.string(text)
    }
    fn null(&mut self) -> Result<(), Error> {
        poll(self.admission)?;
        self.writer.null()
    }
}

/// Ordinary Encode implementations use this same component recipe.
pub(super) fn plain<T: IdentityEncoding + ?Sized, S: Sink + ?Sized>(
    value: &T,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    value.write_identity(&mut Canonical {
        writer,
        admission: None,
    })
}

struct Component<'v, 'a, 'b, T: ?Sized> {
    value: &'v T,
    admission: Option<&'a Admission<'b>>,
}

impl<T: IdentityEncoding + ?Sized> Encode for Component<'_, '_, '_, T> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        self.value.write_identity(&mut Canonical {
            writer,
            admission: self.admission,
        })
    }
}

struct Buffer<'a, 'b> {
    bytes: Vec<u8>,
    admission: Option<&'a Admission<'b>>,
}

impl Sink for Buffer<'_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let Some(admission) = self.admission else {
            return self.bytes.write_bytes(bytes);
        };
        admission.admit(admission.poll())?;
        admission.admit(admission.reserve_vec(&mut self.bytes, bytes.len()))?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

fn component<T: IdentityEncoding + ?Sized>(
    value: &T,
    limits: Limits,
    admission: Option<&Admission<'_>>,
) -> Result<Vec<u8>, IdentityError> {
    let value = Component { value, admission };
    let mut output = Buffer {
        bytes: Vec::new(),
        admission,
    };
    match admission {
        Some(admission) => {
            filament_canonical::encode_with_reservation(
                &mut output,
                &value,
                limits,
                &mut CodecReservation(admission),
            )?;
        }
        None => {
            filament_canonical::encode(&mut output, &value, limits)?;
        }
    }
    Ok(output.bytes)
}

fn room(
    output: &mut String,
    additional: usize,
    admission: Option<&Admission<'_>>,
) -> Result<(), IdentityError> {
    if let Some(admission) = admission {
        admission.reserve_text(output, additional)?;
    }
    Ok(())
}

fn decimal(value: usize, admission: Option<&Admission<'_>>) -> Result<String, IdentityError> {
    let digits = usize::try_from(value.checked_ilog10().map_or(1, |digits| digits + 1))
        .map_err(|_| unrepresentable())?;
    write_decimal(value, digits, admission)
}

pub(super) fn unsigned(
    value: u64,
    admission: Option<&Admission<'_>>,
) -> Result<String, IdentityError> {
    let digits = usize::try_from(value.checked_ilog10().map_or(1, |digits| digits + 1))
        .map_err(|_| unrepresentable())?;
    write_decimal(value, digits, admission)
}

fn write_decimal(
    value: impl std::fmt::Display,
    digits: usize,
    admission: Option<&Admission<'_>>,
) -> Result<String, IdentityError> {
    let Some(admission) = admission else {
        return Ok(value.to_string());
    };
    admission.poll()?;
    let mut text = String::new();
    admission.reserve_text(&mut text, digits)?;
    write!(&mut text, "{value}").map_err(|_| Error::Internal {
        invariant: "native position decimal write",
    })?;
    Ok(text)
}

pub(super) fn copy_text(text: &str, admission: &Admission<'_>) -> Result<String, IdentityError> {
    admission.poll()?;
    let mut copied = String::new();
    admission.reserve_text(&mut copied, text.len())?;
    copied.push_str(text);
    Ok(copied)
}

fn equal(
    left: &str,
    right: &str,
    admission: Option<&Admission<'_>>,
) -> Result<bool, IdentityError> {
    let (mut left, mut right) = (left.bytes(), right.bytes());
    loop {
        if let Some(admission) = admission {
            admission.poll()?;
        }
        match (left.next(), right.next()) {
            (Some(left), Some(right)) if left == right => {}
            (None, None) => return Ok(true),
            _ => return Ok(false),
        }
    }
}

pub(super) fn encode(
    identity: &PlaceIdentity,
    limits: Limits,
    admission: Option<&Admission<'_>>,
) -> Result<String, IdentityError> {
    match admission {
        Some(admission) => identity.validate_indices_using(
            &mut || Ok(admission.poll()?),
            &mut |position| decimal(position, Some(admission)),
            &mut |left, right| equal(left, right, Some(admission)),
        )?,
        None => identity.validate_indices()?,
    }
    let components = [
        component(&identity.population, limits, admission)?,
        component(identity.owner.as_str(), limits, admission)?,
        component(&identity.template.scope, limits, admission)?,
        component(&Path(&identity.template.path), limits, admission)?,
        component(&Indices(&identity.indices), limits, admission)?,
    ];
    let mut text = String::new();
    room(&mut text, "place/v2".len(), admission)?;
    text.push_str("place/v2");
    for component in components {
        if let Some(admission) = admission {
            admission.poll()?;
        }
        let required = text
            .len()
            .saturating_add(1)
            .saturating_add(component.len().saturating_mul(2));
        check_bytes(required, limits)?;
        let additional = required
            .checked_sub(text.len())
            .ok_or_else(unrepresentable)?;
        room(&mut text, additional, admission)?;
        text.push('/');
        for byte in component {
            const HEX: &[u8; 16] = b"0123456789abcdef";
            if let Some(admission) = admission {
                admission.poll()?;
            }
            text.push(char::from(HEX[usize::from(byte >> 4)]));
            text.push(char::from(HEX[usize::from(byte & 15)]));
        }
    }
    Ok(text)
}
