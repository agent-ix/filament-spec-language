// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission for the original five-component place identity writer.

use ix_trace_rs::implements;
use std::cell::RefCell;
use std::fmt::Write as _;

use filament_canonical::{Encode, Error, Limits, Sink, Writer};
use filament_exact::IntegerDecimalBudget;

use super::{check_bytes, IdentityError, Indices, Path, PlaceIdentity};

type Owner<'a, B> = RefCell<&'a mut B>;

// Existing IntegerDecimalBudget entrypoints keep their original capacity
// accounting. The prepared decoder uses the actual logical/physical owner.
pub(super) trait EncodingBudget {
    fn codec_work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied>;
    fn initialize(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied>;
    fn capacity(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied>;
    fn native_request(
        &mut self,
        request: filament_canonical::ReservationRequest,
    ) -> Result<(), filament_exact::ReservationDenied>;
}

impl<B: IntegerDecimalBudget + ?Sized> EncodingBudget for B {
    fn codec_work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.work(units)
    }
    fn initialize(&mut self, _: usize) -> Result<(), filament_exact::ReservationDenied> {
        Ok(())
    }
    fn capacity(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.reserve(bytes)
    }
    fn native_request(
        &mut self,
        request: filament_canonical::ReservationRequest,
    ) -> Result<(), filament_exact::ReservationDenied> {
        match request {
            filament_canonical::ReservationRequest::Capacity { bytes } => self.reserve(bytes),
            // Preserve the existing entrypoints' original callback policy.
            _ => Ok(()),
        }
    }
}

struct Prepared<'o, 'b, B: ?Sized>(&'o Owner<'b, B>);
impl<B: fsl_foundation::budget::DiagnosticPreparationBudget + ?Sized> EncodingBudget
    for Prepared<'_, '_, B>
{
    fn codec_work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.0.borrow_mut().work(units)
    }
    fn initialize(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.0.borrow_mut().reserve(bytes)
    }
    fn capacity(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.0.borrow_mut().permit_allocation(bytes)
    }
    fn native_request(
        &mut self,
        request: filament_canonical::ReservationRequest,
    ) -> Result<(), filament_exact::ReservationDenied> {
        match request {
            filament_canonical::ReservationRequest::Capacity { bytes } => self.capacity(bytes),
            filament_canonical::ReservationRequest::Work { units, .. } => self
                .codec_work(u64::try_from(units).map_err(|_| filament_exact::ReservationDenied)?),
            filament_canonical::ReservationRequest::Initialized { bytes, .. } => {
                self.initialize(bytes)
            }
            _ => Err(filament_exact::ReservationDenied),
        }
    }
}

#[implements("FR-230-AC-45", "FR-226-AC-13")]
pub(super) fn encode_prepared<B: fsl_foundation::budget::DiagnosticPreparationBudget + ?Sized>(
    identity: &PlaceIdentity,
    limits: Limits,
    owner: &Owner<'_, B>,
) -> Result<String, IdentityError> {
    let mut prepared = Prepared(owner);
    encode(identity, limits, Some(&RefCell::new(&mut prepared)))
}

#[implements("FR-226-AC-13")]
pub(super) fn position_prepared<B: fsl_foundation::budget::DiagnosticPreparationBudget + ?Sized>(
    position: usize,
    owner: &Owner<'_, B>,
) -> Result<String, IdentityError> {
    let mut prepared = Prepared(owner);
    decimal(position, Some(&RefCell::new(&mut prepared)))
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

fn work<B: EncodingBudget + ?Sized>(owner: Option<&Owner<'_, B>>, units: u64) -> Result<(), Error> {
    match owner {
        Some(owner) => owner
            .borrow_mut()
            .codec_work(units)
            .map_err(|_| Error::ReservationDenied { requested: 0 }),
        None => Ok(()),
    }
}

fn storage<B: EncodingBudget + ?Sized>(
    owner: Option<&Owner<'_, B>>,
    bytes: usize,
) -> Result<(), Error> {
    match owner {
        Some(owner) => owner
            .borrow_mut()
            .capacity(bytes)
            .map_err(|_| Error::ReservationDenied { requested: bytes }),
        None => Ok(()),
    }
}

#[implements("FR-226-AC-13")]
fn initialize<B: EncodingBudget + ?Sized>(
    owner: Option<&Owner<'_, B>>,
    bytes: usize,
) -> Result<(), Error> {
    if let (Some(owner), true) = (owner, bytes != 0) {
        owner
            .borrow_mut()
            .initialize(bytes)
            .map_err(|_| Error::ReservationDenied { requested: bytes })?;
    }
    Ok(())
}

fn count(bytes: usize) -> Result<u64, Error> {
    u64::try_from(bytes).map_err(|_| Error::Allocation {
        requested: usize::MAX,
    })
}

struct Canonical<'w, 's, 'o, 'b, S: Sink + ?Sized, B: ?Sized> {
    writer: &'w mut Writer<'s, S>,
    owner: Option<&'o Owner<'b, B>>,
}

impl<S: Sink + ?Sized, B: EncodingBudget + ?Sized> IdentityWriter
    for Canonical<'_, '_, '_, '_, S, B>
{
    fn begin_array(&mut self) -> Result<(), Error> {
        work(self.owner, 1)?;
        self.writer.begin_array()
    }
    fn end_array(&mut self) -> Result<(), Error> {
        work(self.owner, 1)?;
        self.writer.end_array()
    }
    fn string(&mut self, text: &str) -> Result<(), Error> {
        work(self.owner, 1)?;
        work(self.owner, count(text.len())?)?;
        self.writer.string(text)
    }
    fn null(&mut self) -> Result<(), Error> {
        work(self.owner, 1)?;
        self.writer.null()
    }
}

/// Ordinary Encode implementations use this same component recipe.
pub(super) fn plain<T: IdentityEncoding + ?Sized, S: Sink + ?Sized>(
    value: &T,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    value.write_identity(&mut Canonical::<_, dyn IntegerDecimalBudget> {
        writer,
        owner: None,
    })
}

struct Component<'v, 'o, 'b, T: ?Sized, B: ?Sized> {
    value: &'v T,
    owner: Option<&'o Owner<'b, B>>,
}

impl<T: IdentityEncoding + ?Sized, B: EncodingBudget + ?Sized> Encode
    for Component<'_, '_, '_, T, B>
{
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        self.value.write_identity(&mut Canonical {
            writer,
            owner: self.owner,
        })
    }
}

struct Provision<'o, 'b, B: ?Sized>(Option<&'o Owner<'b, B>>);
impl<B: EncodingBudget + ?Sized> filament_canonical::Reservation for Provision<'_, '_, B> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        work(self.0, 1).map_err(|_| filament_canonical::ReservationDenied)?;
        storage(self.0, bytes).map_err(|_| filament_canonical::ReservationDenied)
    }
    fn request(
        &mut self,
        request: filament_canonical::ReservationRequest,
    ) -> Result<(), filament_canonical::ReservationDenied> {
        if let filament_canonical::ReservationRequest::Capacity { bytes } = request {
            return self.reserve(bytes);
        }
        match self.0 {
            Some(owner) => owner
                .borrow_mut()
                .native_request(request)
                .map_err(|_| filament_canonical::ReservationDenied),
            None => Ok(()),
        }
    }
}

struct Buffer<'o, 'b, B: ?Sized> {
    bytes: Vec<u8>,
    owner: Option<&'o Owner<'b, B>>,
}
impl<B: EncodingBudget + ?Sized> Sink for Buffer<'_, '_, B> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let Some(owner) = self.owner else {
            return self.bytes.write_bytes(bytes);
        };
        work(Some(owner), count(bytes.len())?)?;
        let required = self
            .bytes
            .len()
            .checked_add(bytes.len())
            .ok_or(Error::Allocation {
                requested: usize::MAX,
            })?;
        initialize(Some(owner), bytes.len())?;
        if required > self.bytes.capacity() {
            storage(Some(owner), required)?;
            self.bytes
                .try_reserve_exact(bytes.len())
                .map_err(|_| Error::Allocation {
                    requested: required,
                })?;
        }
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

fn component<T: IdentityEncoding + ?Sized, B: EncodingBudget + ?Sized>(
    value: &T,
    limits: Limits,
    owner: Option<&Owner<'_, B>>,
) -> Result<Vec<u8>, IdentityError> {
    let value = Component { value, owner };
    let mut output = Buffer {
        bytes: Vec::new(),
        owner,
    };
    match owner {
        Some(_) => {
            let mut provision = Provision(owner);
            filament_canonical::encode_with_reservation(
                &mut output,
                &value,
                limits,
                &mut provision,
            )?;
        }
        None => {
            filament_canonical::encode(&mut output, &value, limits)?;
        }
    }
    Ok(output.bytes)
}

fn room<B: EncodingBudget + ?Sized>(
    output: &mut String,
    additional: usize,
    owner: Option<&Owner<'_, B>>,
) -> Result<(), Error> {
    let required = output
        .len()
        .checked_add(additional)
        .ok_or(Error::Allocation {
            requested: usize::MAX,
        })?;
    initialize(owner, additional)?;
    if owner.is_some() && required > output.capacity() {
        storage(owner, required)?;
        output
            .try_reserve_exact(additional)
            .map_err(|_| Error::Allocation {
                requested: required,
            })?;
    }
    Ok(())
}

fn decimal<B: EncodingBudget + ?Sized>(
    value: usize,
    owner: Option<&Owner<'_, B>>,
) -> Result<String, IdentityError> {
    let digits =
        usize::try_from(value.checked_ilog10().map_or(1, |digits| digits + 1)).map_err(|_| {
            Error::Allocation {
                requested: usize::MAX,
            }
        })?;
    write_decimal(value, digits, owner)
}

pub(super) fn unsigned<B: EncodingBudget + ?Sized>(
    value: u64,
    owner: Option<&Owner<'_, B>>,
) -> Result<String, IdentityError> {
    let digits =
        usize::try_from(value.checked_ilog10().map_or(1, |digits| digits + 1)).map_err(|_| {
            Error::Allocation {
                requested: usize::MAX,
            }
        })?;
    write_decimal(value, digits, owner)
}

fn write_decimal<B: EncodingBudget + ?Sized>(
    value: impl std::fmt::Display,
    digits: usize,
    owner: Option<&Owner<'_, B>>,
) -> Result<String, IdentityError> {
    work(owner, count(digits)?)?;
    if owner.is_none() {
        return Ok(value.to_string());
    }
    let mut text = String::new();
    room(&mut text, digits, owner)?;
    write!(&mut text, "{value}").map_err(|_| Error::Internal {
        invariant: "native position decimal write",
    })?;
    Ok(text)
}

pub(super) fn copy_text<B: EncodingBudget + ?Sized>(
    text: &str,
    owner: &Owner<'_, B>,
) -> Result<String, IdentityError> {
    work(Some(owner), count(text.len())?)?;
    let mut copied = String::new();
    room(&mut copied, text.len(), Some(owner))?;
    copied.push_str(text);
    Ok(copied)
}

fn equal<B: EncodingBudget + ?Sized>(
    left: &str,
    right: &str,
    owner: Option<&Owner<'_, B>>,
) -> Result<bool, IdentityError> {
    let (mut left, mut right) = (left.bytes(), right.bytes());
    loop {
        work(owner, 1)?;
        match (left.next(), right.next()) {
            (Some(left), Some(right)) if left == right => {}
            (None, None) => return Ok(true),
            _ => return Ok(false),
        }
    }
}

pub(super) fn encode<B: EncodingBudget + ?Sized>(
    identity: &PlaceIdentity,
    limits: Limits,
    owner: Option<&Owner<'_, B>>,
) -> Result<String, IdentityError> {
    match owner {
        Some(_) => identity.validate_indices_using(
            &mut || {
                work(owner, 1)?;
                Ok(())
            },
            &mut |position| decimal(position, owner),
            &mut |left, right| equal(left, right, owner),
        )?,
        None => identity.validate_indices()?,
    }
    let components = [
        component(&identity.population, limits, owner)?,
        component(identity.owner.as_str(), limits, owner)?,
        component(&identity.template.scope, limits, owner)?,
        component(&Path(&identity.template.path), limits, owner)?,
        component(&Indices(&identity.indices), limits, owner)?,
    ];
    let mut text = String::new();
    room(&mut text, "place/v2".len(), owner)?;
    work(owner, count("place/v2".len())?)?;
    text.push_str("place/v2");
    for component in components {
        work(owner, 1)?;
        let required = text
            .len()
            .saturating_add(1)
            .saturating_add(component.len().saturating_mul(2));
        check_bytes(required, limits)?;
        let additional = required.checked_sub(text.len()).ok_or(Error::Allocation {
            requested: usize::MAX,
        })?;
        room(&mut text, additional, owner)?;
        work(owner, 1)?;
        text.push('/');
        for byte in component {
            const HEX: &[u8; 16] = b"0123456789abcdef";
            work(owner, 2)?;
            text.push(char::from(HEX[usize::from(byte >> 4)]));
            text.push(char::from(HEX[usize::from(byte & 15)]));
        }
    }
    Ok(text)
}
