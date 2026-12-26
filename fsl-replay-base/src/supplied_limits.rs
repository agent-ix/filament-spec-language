// SPDX-License-Identifier: AGPL-3.0-or-later
//! The strict wire reader of `limits.supplied` (FSpec FR-323), shared by the
//! replay request and the command request.

use filament_semantic_value::supplied_stop::SuppliedLimits;
use fsl_foundation::diagnostic::Code;

/// Why a wire `limits.supplied` object is refused before anything is
/// consumed (FSpec FR-323 AC-10): the object is closed and its magnitude
/// ceiling is an exact unsigned 64-bit integer.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum SuppliedLimitsRefusal {
    /// `limits.supplied` is not a JSON object.
    #[error("invalid_runtime_input/invalid-value: limits.supplied is not an object")]
    NotAnObject,
    /// The object names a member that is no ceiling.
    #[error("invalid_runtime_input/unknown-member: limits.supplied has no member `{name}`")]
    UnknownMember {
        /// The member as the wire wrote it.
        name: String,
    },
    /// A ceiling is absent: the effective object is complete, with no
    /// fallback to another limit or to a default.
    #[error("invalid_runtime_input/invalid-value: limits.supplied lacks `{member}`")]
    Incomplete {
        /// The absent ceiling's setting name.
        member: &'static str,
    },
    /// A ceiling is not an exact unsigned 64-bit integer.
    #[error("invalid_runtime_input/invalid-value: limits.supplied `{member}` is not an unsigned 64-bit integer")]
    NotUnsigned64 {
        /// The ceiling's setting name.
        member: &'static str,
    },
}

impl SuppliedLimitsRefusal {
    /// The catalog code of this refusal.
    pub const fn code(&self) -> Code {
        Code::InvalidRuntimeInput
    }
}

/// Read the exact `u64` `numeric_magnitude_bits` from a closed wire
/// `limits.supplied` object (FSpec FR-323 AC-10).
///
/// # Errors
///
/// [`SuppliedLimitsRefusal`] for a non-object, an unknown member, a missing
/// ceiling or a ceiling that is no `u64`.
pub fn read_supplied_limits(
    value: &serde_json::Value,
) -> Result<SuppliedLimits, SuppliedLimitsRefusal> {
    const MAGNITUDE: &str = "numeric_magnitude_bits";
    let serde_json::Value::Object(members) = value else {
        return Err(SuppliedLimitsRefusal::NotAnObject);
    };
    if let Some(name) = members
        .keys()
        .find(|name| name.as_str() != MAGNITUDE)
    {
        return Err(SuppliedLimitsRefusal::UnknownMember { name: name.clone() });
    }
    let magnitude = members
        .get(MAGNITUDE)
        .ok_or(SuppliedLimitsRefusal::Incomplete { member: MAGNITUDE })?
        .as_u64()
        .ok_or(SuppliedLimitsRefusal::NotUnsigned64 { member: MAGNITUDE })?;
    Ok(SuppliedLimits::default().with_numeric_magnitude_bits(magnitude))
}
