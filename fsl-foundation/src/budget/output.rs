// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request-owned work and canonical output-byte admission.

use core::mem::size_of;
use ix_trace_rs::implements;

/// The finite limits of one request's output owner.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OutputAdmissionLimits {
    /// Maximum cumulative output preparation work units.
    pub work_units: u64,
    /// Maximum cumulative canonical output bytes retained, from `emit.output_bytes`.
    pub output_bytes: u64,
}

/// Why the output owner refused a request.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OutputAdmissionFailure {
    /// The cumulative work limit could not cover this request.
    Work {
        /// The output owner's work limit.
        limit: u64,
        /// Work already admitted.
        consumed: u64,
        /// Work requested by the refused operation.
        requested: u64,
    },
    /// The cumulative output-byte limit could not cover this request.
    OutputBytes {
        /// The output owner's byte limit.
        limit: u64,
        /// Output bytes already admitted.
        consumed: u64,
        /// Output bytes requested by the refused operation.
        requested: u64,
    },
}

/// One request-scoped output owner. Work and output bytes are separate and cumulative.
#[derive(Debug, Eq, PartialEq)]
pub struct OutputAdmission {
    limits: OutputAdmissionLimits,
    work_units: u64,
    retained_output_bytes: u64,
}

impl OutputAdmission {
    /// Start one output owner with the originating request's finite limits.
    #[must_use]
    pub const fn new(limits: OutputAdmissionLimits) -> Self {
        Self {
            limits,
            work_units: 0,
            retained_output_bytes: 0,
        }
    }

    /// Admit path traversal or canonical key encoding work before performing it.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub fn admit_work(&mut self, units: u64) -> Result<(), OutputAdmissionFailure> {
        let next = self
            .work_units
            .checked_add(units)
            .ok_or(OutputAdmissionFailure::Work {
                limit: self.limits.work_units,
                consumed: self.work_units,
                requested: units,
            })?;
        if next > self.limits.work_units {
            return Err(OutputAdmissionFailure::Work {
                limit: self.limits.work_units,
                consumed: self.work_units,
                requested: units,
            });
        }
        self.work_units = next;
        Ok(())
    }

    /// Admit canonical JSON bytes before retaining them in the output value.
    #[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub fn admit_output_bytes(&mut self, bytes: usize) -> Result<(), OutputAdmissionFailure> {
        let requested = u64::try_from(bytes).map_err(|_| OutputAdmissionFailure::OutputBytes {
            limit: self.limits.output_bytes,
            consumed: self.retained_output_bytes,
            requested: u64::MAX,
        })?;
        let next = self.retained_output_bytes.checked_add(requested).ok_or(
            OutputAdmissionFailure::OutputBytes {
                limit: self.limits.output_bytes,
                consumed: self.retained_output_bytes,
                requested,
            },
        )?;
        if next > self.limits.output_bytes {
            return Err(OutputAdmissionFailure::OutputBytes {
                limit: self.limits.output_bytes,
                consumed: self.retained_output_bytes,
                requested,
            });
        }
        self.retained_output_bytes = next;
        Ok(())
    }

    /// Bound native reservation and initialization for values retained only
    /// to materialize this request's output. These bytes share the same
    /// conservative output-retention ceiling, but retain their distinct
    /// funding semantics instead of being called canonical wire bytes.
    #[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub fn admit_output_materialization(
        &mut self,
        bytes: usize,
    ) -> Result<(), OutputAdmissionFailure> {
        self.admit_output_bytes(bytes)
    }

    /// Route a semantic-value projection request to this output owner while
    /// preserving the request's work and materialization semantics.
    #[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub fn admit_value_funding(
        &mut self,
        request: filament_exact::ValueFundingRequest,
    ) -> Result<(), OutputAdmissionFailure> {
        match request {
            filament_exact::ValueFundingRequest::Work { units } => self.admit_work(units),
            filament_exact::ValueFundingRequest::InitializeInteger {
                initialized_limbs32,
                ..
            } => initialized_limbs32
                .checked_mul(size_of::<u32>())
                .ok_or(OutputAdmissionFailure::OutputBytes {
                    limit: self.limits.output_bytes,
                    consumed: self.retained_output_bytes,
                    requested: u64::MAX,
                })
                .and_then(|bytes| self.admit_output_materialization(bytes)),
            filament_exact::ValueFundingRequest::InitializePayload {
                retention,
                initialized_bytes,
            } => match retention {
                filament_exact::ValueRetention::Temporary => {
                    let units = u64::try_from(initialized_bytes).map_err(|_| {
                        OutputAdmissionFailure::Work {
                            limit: self.limits.work_units,
                            consumed: self.work_units,
                            requested: u64::MAX,
                        }
                    })?;
                    self.admit_work(units)
                }
                filament_exact::ValueRetention::Kept => {
                    self.admit_output_materialization(initialized_bytes)
                }
            },
            filament_exact::ValueFundingRequest::Reserve { bytes } => {
                self.admit_output_materialization(bytes)
            }
        }
    }

    /// The work units admitted so far.
    #[must_use]
    pub const fn work_units(&self) -> u64 {
        self.work_units
    }

    /// Retained native materialization and canonical output bytes admitted.
    #[must_use]
    pub const fn output_bytes(&self) -> u64 {
        self.retained_output_bytes
    }

    /// The originating request's retained-output ceiling.
    #[must_use]
    pub const fn output_limit(&self) -> u64 {
        self.limits.output_bytes
    }

    /// The originating request's comparison and output-preparation work ceiling.
    #[must_use]
    pub const fn work_limit(&self) -> u64 {
        self.limits.work_units
    }
}

#[cfg(test)]
mod tests {
    use super::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
    use ix_trace_rs::trace;

    /// Work and canonical output bytes have independent finite counters.
    #[test]
    #[trace("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    fn output_admission_charges_work_and_canonical_bytes_atomically() {
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 3,
            output_bytes: 12,
        });
        owner.admit_work(2).expect("two output work units fit");
        owner.admit_output_bytes(8).expect("eight output bytes fit");
        assert_eq!(
            owner.admit_work(2),
            Err(OutputAdmissionFailure::Work {
                limit: 3,
                consumed: 2,
                requested: 2,
            })
        );
        assert_eq!(
            owner.admit_output_bytes(5),
            Err(OutputAdmissionFailure::OutputBytes {
                limit: 12,
                consumed: 8,
                requested: 5,
            })
        );
        assert_eq!(owner.work_units(), 2);
        assert_eq!(owner.output_bytes(), 8);
    }

    /// Native bytes materialized for output and final canonical bytes share
    /// one conservative retained-output ceiling.
    #[test]
    #[trace("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    fn output_materialization_and_wire_bytes_share_the_retained_cap() {
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 1,
            output_bytes: 12,
        });
        owner
            .admit_output_materialization(8)
            .expect("projection storage fits the request output cap");
        assert_eq!(
            owner.admit_output_bytes(5),
            Err(OutputAdmissionFailure::OutputBytes {
                limit: 12,
                consumed: 8,
                requested: 5,
            })
        );
        assert_eq!(owner.output_bytes(), 8);
    }
}
