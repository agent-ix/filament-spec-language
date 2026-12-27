// SPDX-License-Identifier: AGPL-3.0-or-later
//! The real child's PL-3 test exchange carries one canonical integer each way.

use std::io::{self, Read, Write};

use filament_exact::Value;
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::value_wire::{decode_element, encode_element, ValueWireContext};

pub(super) fn write(
    mut output: impl Write,
    value: &Value,
    limits: WireLimits<'_>,
) -> io::Result<()> {
    let bytes = encode_element(value, &limits).map_err(io::Error::other)?;
    let bytes = bytes.get().as_bytes();
    let length = u64::try_from(bytes.len()).map_err(io::Error::other)?;
    output.write_all(&length.to_be_bytes())?;
    output.write_all(bytes)?;
    output.flush()
}

pub(super) fn read(mut input: impl Read, context: ValueWireContext<'_>) -> io::Result<Value> {
    let mut header = [0; 8];
    input.read_exact(&mut header)?;
    let length = usize::try_from(u64::from_be_bytes(header)).map_err(io::Error::other)?;
    let mut buffer = [0; 64];
    let bytes = buffer
        .get_mut(..length)
        .ok_or_else(|| io::Error::other("oversized fixture integer frame"))?;
    input.read_exact(bytes)?;
    if input.read(&mut [0])? != 0 {
        return Err(io::Error::other("data after the fixture frame"));
    }
    let document =
        filament_canonical::read(bytes, u64::from_be_bytes(header)).map_err(io::Error::other)?;
    let value = decode_element(document.root(), context).map_err(io::Error::other)?;
    let canonical = encode_element(&value, &context.limits()).map_err(io::Error::other)?;
    if !matches!(value, Value::Integer(_)) || canonical.get().as_bytes() != bytes {
        return Err(io::Error::other("expected a canonical fixture integer"));
    }
    Ok(value)
}
