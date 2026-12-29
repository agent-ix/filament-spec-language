// SPDX-License-Identifier: AGPL-3.0-or-later
//! A deliberately narrow CUDA consumer for CPU-prepared native clauses.
//!
//! This adapter currently supports bounded `Postcondition` batches whose rows
//! all select the same checked clause. The clause root must compare one
//! bounded-integer `Local` rank with one integer literal rank using a direct
//! equality or ordering operator. The local and literal ranks must fit the
//! CUDA word ABI. The verifier does not enumerate, pack, settle, or replay
//! candidates; it consumes only the rows and exact binding supplied by the CPU
//! owner. Other native phases and expression shapes return an operational
//! provider error.

use std::ffi::CString;
use std::num::NonZeroUsize;

use filament_exact::Cancel;
use fsl_eval::simulation::{
    NativeCandidatePhase, NativeCandidatePhaseDisposition, NativeCandidatePhaseObserver,
    NativeCandidatePhaseOutcome, NativeCandidatePhaseReply, NativeCandidatePhaseVerifier,
    NativeCandidateVerifierBinding, NativeCandidateVerifierError, NativeClause, NativeExpression,
    NativeKernelProviderFailure, NativeLiteral, NativePreparedCandidateBatch, NativeValueDomain,
};
use fsl_gpu::{GpuDevice, GpuError, PreparedU32Kernel, U32Launch, U32_BLOCK_THREADS};
use ix_trace_rs::implements;

const ENTRY: &std::ffi::CStr = c"fsl_native_postcondition_rank";
const U32_MAX_RANK: u128 = u32::MAX as u128;

/// Why this concrete provider could not verify a native candidate batch.
#[derive(Debug, thiserror::Error)]
pub enum NativeCandidateGpuVerifierError {
    /// The provider supports only a single selected postcondition clause per batch.
    #[error("native GPU verifier does not support phase {0:?}")]
    UnsupportedPhase(NativeCandidatePhase),
    /// A clause is outside this provider's checked-integer comparison profile.
    #[error("native GPU verifier does not support this postcondition expression")]
    UnsupportedExpression,
    /// One page contains different selected clause identities.
    #[error("native GPU verifier requires one selected clause identity per batch")]
    MixedClauseBatch,
    /// The bound operation, packed layout, or prepared rows do not match.
    #[error("native GPU verifier rejected the bound batch: {0:?}")]
    Binding(fsl_eval::simulation::NativeCandidateBindingError),
    /// A selected postcondition identity is outside the bound operation.
    #[error("native GPU verifier could not find the selected postcondition")]
    UnknownPostcondition,
    /// A packed predecessor or candidate row violates the exact v1 padding ABI.
    #[error("native GPU verifier row {row} has an invalid packed {state} row: {cause:?}")]
    InvalidPackedRow {
        /// Global candidate ordinal with an invalid packed row.
        row: u128,
        /// Which side of the candidate pair failed validation.
        state: &'static str,
        /// Exact v1 row-layout refusal.
        cause: fsl_eval::simulation::NativePackedRowError,
    },
    /// A row does not carry a local rank required by the clause.
    #[error("native GPU verifier row {row} omits local slot {slot}")]
    MissingLocal {
        /// Global candidate ordinal whose clause input is incomplete.
        row: u128,
        /// Checked local slot required by the selected clause.
        slot: u32,
    },
    /// A row-local rank or literal cannot be represented by the U32 device ABI.
    #[error("native GPU verifier rank {rank} is outside the U32 device profile")]
    RankOutsideU32 {
        /// Exact full-width rank that cannot be narrowed to the device word.
        rank: u128,
    },
    /// A row-local rank is outside the checked finite integer domain.
    #[error("native GPU verifier row {row} has a rank outside its checked domain")]
    RankOutsideDomain {
        /// Global candidate ordinal with a rank outside its checked domain.
        row: u128,
    },
    /// The configured row ceiling or the device ABI cannot represent the page.
    #[error("native GPU verifier page exceeds its configured row limit")]
    RowLimit,
    /// Host input or output allocation failed before any result was published.
    #[error("native GPU verifier could not allocate {rows} rows of host storage")]
    HostAllocation {
        /// Number of rows for which host storage could not be reserved.
        rows: usize,
    },
    /// The device returned an output that was not one Boolean per input row.
    #[error("native GPU verifier received an invalid output at row {0}")]
    InvalidOutput(usize),
    /// The internally constructed reply failed the public batch contract.
    #[error("native GPU verifier constructed an invalid reply: {0:?}")]
    InvalidReply(fsl_eval::simulation::NativeCandidateBatchError),
    /// CUDA admission or execution failed. This remains operational and is
    /// never converted into an FSL `NativeCandidatePhaseStop`.
    #[error(transparent)]
    Device(#[from] GpuError),
    /// The generated trusted PTX module was not a valid C string.
    #[error("native GPU verifier generated an invalid PTX module")]
    InvalidModule,
}

/// Optional CUDA verifier for bounded native postcondition pages.
///
/// The verifier stores no CUDA context or kernel handle, so it satisfies the
/// shared `Send + Sync` provider trait without moving thread-affine device
/// handles. Each `verify` call prepares and dispatches its bounded page on the
/// calling thread.
pub struct NativeCandidateGpuVerifier {
    binding: NativeCandidateVerifierBinding,
    max_rows: NonZeroUsize,
    max_device_bytes: usize,
    cancel: Cancel,
    attested_model: Option<bool>,
    supports_all_postconditions: bool,
}

impl NativeCandidateGpuVerifier {
    /// Bind this provider to one checked model, exact packed-layout view, and
    /// operation. `max_rows` and `max_device_bytes` bound each provider call.
    #[must_use]
    pub fn new(
        binding: NativeCandidateVerifierBinding,
        max_rows: NonZeroUsize,
        max_device_bytes: usize,
        cancel: Cancel,
    ) -> Self {
        let mut verifier = Self {
            binding,
            max_rows,
            max_device_bytes,
            cancel,
            attested_model: None,
            supports_all_postconditions: false,
        };
        let clause_count = verifier.binding.operation().postconditions.len();
        verifier.supports_all_postconditions =
            clause_count > 0 && (0..clause_count).all(|index| verifier.supports_clause(index));
        verifier
    }

    fn supports_clause(&self, clause_index: usize) -> bool {
        self.binding
            .operation()
            .postconditions
            .get(clause_index)
            .is_some_and(|clause| self.predicate_for_clause(clause).is_ok())
    }

    fn program(
        &self,
        batch: &NativePreparedCandidateBatch,
    ) -> Result<RankPredicate, NativeCandidateGpuVerifierError> {
        if batch.phase() != NativeCandidatePhase::Postcondition {
            return Err(NativeCandidateGpuVerifierError::UnsupportedPhase(
                batch.phase(),
            ));
        }
        let Some(first) = batch.rows().first() else {
            return Ok(RankPredicate {
                local_index: 0,
                local_slot: 0,
                comparator: Comparator::Less,
                domain_cardinality: 1,
                literal_rank: 0,
            });
        };
        let identity = first
            .postcondition
            .ok_or(NativeCandidateGpuVerifierError::UnknownPostcondition)?;
        if batch
            .rows()
            .iter()
            .any(|row| row.postcondition != Some(identity))
        {
            return Err(NativeCandidateGpuVerifierError::MixedClauseBatch);
        }
        if identity.operation != first.operation {
            return Err(NativeCandidateGpuVerifierError::UnknownPostcondition);
        }
        let operation = self.binding.operation();
        let clause_index = usize::try_from(identity.index)
            .map_err(|_| NativeCandidateGpuVerifierError::UnknownPostcondition)?;
        let clause = operation
            .postconditions
            .get(clause_index)
            .ok_or(NativeCandidateGpuVerifierError::UnknownPostcondition)?;
        self.predicate_for_clause(clause)
    }

    fn predicate_for_clause(
        &self,
        clause: &NativeClause,
    ) -> Result<RankPredicate, NativeCandidateGpuVerifierError> {
        let root = clause
            .nodes
            .get(clause.root)
            .ok_or(NativeCandidateGpuVerifierError::UnsupportedExpression)?;
        let (left, right, comparator) = match &root.expression {
            NativeExpression::Equal(left, right) => (*left, *right, Comparator::Equal),
            NativeExpression::NotEqual(left, right) => (*left, *right, Comparator::NotEqual),
            NativeExpression::Less(left, right) => (*left, *right, Comparator::Less),
            NativeExpression::LessEqual(left, right) => (*left, *right, Comparator::LessEqual),
            NativeExpression::Greater(left, right) => (*left, *right, Comparator::Greater),
            NativeExpression::GreaterEqual(left, right) => {
                (*left, *right, Comparator::GreaterEqual)
            }
            _ => return Err(NativeCandidateGpuVerifierError::UnsupportedExpression),
        };
        let left = clause
            .nodes
            .get(left)
            .ok_or(NativeCandidateGpuVerifierError::UnsupportedExpression)?;
        let right = clause
            .nodes
            .get(right)
            .ok_or(NativeCandidateGpuVerifierError::UnsupportedExpression)?;
        if !matches!(&left.domain, NativeValueDomain::Integer { .. })
            || !matches!(&right.domain, NativeValueDomain::Integer { .. })
        {
            return Err(NativeCandidateGpuVerifierError::UnsupportedExpression);
        }
        let (local_slot, literal_node, coercion, comparator, local_node) =
            match (&left.expression, &right.expression) {
                (
                    NativeExpression::Local(slot),
                    NativeExpression::Literal(NativeLiteral::Integer(_)),
                ) => (*slot, right, None, comparator, left),
                (
                    NativeExpression::Local(slot),
                    NativeExpression::Coerce {
                        value,
                        lower,
                        upper,
                    },
                ) => (
                    *slot,
                    clause
                        .nodes
                        .get(*value)
                        .ok_or(NativeCandidateGpuVerifierError::UnsupportedExpression)?,
                    Some((lower.as_str(), upper.as_str())),
                    comparator,
                    left,
                ),
                (
                    NativeExpression::Literal(NativeLiteral::Integer(_)),
                    NativeExpression::Local(slot),
                ) => (*slot, left, None, comparator.reverse(), right),
                (
                    NativeExpression::Coerce {
                        value,
                        lower,
                        upper,
                    },
                    NativeExpression::Local(slot),
                ) => (
                    *slot,
                    clause
                        .nodes
                        .get(*value)
                        .ok_or(NativeCandidateGpuVerifierError::UnsupportedExpression)?,
                    Some((lower.as_str(), upper.as_str())),
                    comparator.reverse(),
                    right,
                ),
                _ => return Err(NativeCandidateGpuVerifierError::UnsupportedExpression),
            };
        let NativeExpression::Literal(NativeLiteral::Integer(literal_ordinal)) =
            &literal_node.expression
        else {
            return Err(NativeCandidateGpuVerifierError::UnsupportedExpression);
        };
        let local_parameter = clause
            .parameters
            .iter()
            .find(|parameter| parameter.slot == local_slot)
            .ok_or(NativeCandidateGpuVerifierError::UnsupportedExpression)?;
        if &local_node.domain != &local_parameter.domain {
            return Err(NativeCandidateGpuVerifierError::UnsupportedExpression);
        }
        let NativeValueDomain::Integer { lower, upper, .. } = &local_parameter.domain else {
            return Err(NativeCandidateGpuVerifierError::UnsupportedExpression);
        };
        if let Some((coerced_lower, coerced_upper)) = coercion {
            if coerced_lower != lower || coerced_upper != upper {
                return Err(NativeCandidateGpuVerifierError::UnsupportedExpression);
            }
        }
        let lower = lower
            .parse::<i128>()
            .map_err(|_| NativeCandidateGpuVerifierError::UnsupportedExpression)?;
        let upper = upper
            .parse::<i128>()
            .map_err(|_| NativeCandidateGpuVerifierError::UnsupportedExpression)?;
        let cardinality = upper
            .checked_sub(lower)
            .and_then(|width| width.checked_add(1))
            .filter(|width| *width > 0)
            .ok_or(NativeCandidateGpuVerifierError::UnsupportedExpression)?;
        let NativeValueDomain::Integer {
            lower: literal_lower,
            upper: literal_upper,
            ..
        } = &literal_node.domain
        else {
            return Err(NativeCandidateGpuVerifierError::UnsupportedExpression);
        };
        let literal_lower = literal_lower
            .parse::<i128>()
            .map_err(|_| NativeCandidateGpuVerifierError::UnsupportedExpression)?;
        let literal_upper = literal_upper
            .parse::<i128>()
            .map_err(|_| NativeCandidateGpuVerifierError::UnsupportedExpression)?;
        let literal_value = literal_lower
            .checked_add(i128::from(*literal_ordinal))
            .filter(|value| *value <= literal_upper)
            .ok_or(NativeCandidateGpuVerifierError::UnsupportedExpression)?;
        // Native literals retain a rank in their own checked domain. Map that
        // value into the parameter's rank domain before lowering the ordered
        // comparison to the CUDA u32 kernel.
        let literal_rank = literal_value
            .checked_sub(lower)
            .filter(|rank| *rank >= 0 && *rank < cardinality)
            .ok_or(NativeCandidateGpuVerifierError::UnsupportedExpression)?;
        if literal_rank > i128::from(u32::MAX) {
            return Err(NativeCandidateGpuVerifierError::RankOutsideU32 {
                rank: u128::try_from(literal_rank).unwrap_or(u128::MAX),
            });
        }
        let local_index = usize::try_from(local_parameter.slot)
            .map_err(|_| NativeCandidateGpuVerifierError::UnsupportedExpression)?;
        Ok(RankPredicate {
            local_index,
            local_slot,
            comparator,
            domain_cardinality: u128::try_from(cardinality).map_err(|_| {
                NativeCandidateGpuVerifierError::RankOutsideU32 {
                    rank: u128::try_from(cardinality).unwrap_or(u128::MAX),
                }
            })?,
            literal_rank: u32::try_from(literal_rank).map_err(|_| {
                NativeCandidateGpuVerifierError::RankOutsideU32 {
                    rank: u128::try_from(literal_rank).unwrap_or(u128::MAX),
                }
            })?,
        })
    }
}

impl NativeCandidatePhaseObserver for NativeCandidateGpuVerifier {
    fn begin_cursor(&mut self) {
        self.attested_model = None;
    }

    fn bind_model(
        &mut self,
        model: &fsl_eval::simulation::NativeModelIr,
    ) -> Result<(), NativeKernelProviderFailure> {
        let attested = match self.attested_model {
            Some(result) => result,
            None => {
                let result = self
                    .binding
                    .attests_operation(model, self.binding.operation_index());
                self.attested_model = Some(result);
                result
            }
        };
        if attested {
            Ok(())
        } else {
            Err(NativeKernelProviderFailure::MalformedOutput)
        }
    }

    fn binding(&self, operation: u32) -> Option<&NativeCandidateVerifierBinding> {
        (operation == self.binding.operation_index()).then_some(&self.binding)
    }

    fn observes(&self, operation: u32, phase: NativeCandidatePhase) -> bool {
        operation == self.binding.operation_index()
            && phase == NativeCandidatePhase::Postcondition
            && self.supports_all_postconditions
    }

    fn verify(
        &mut self,
        batch: &NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeKernelProviderFailure> {
        match NativeCandidatePhaseVerifier::verify(self, batch) {
            Ok(reply) => Ok(reply),
            Err(NativeCandidateVerifierError::Provider(
                NativeCandidateGpuVerifierError::HostAllocation { .. }
                | NativeCandidateGpuVerifierError::Device(GpuError::HostAllocation { .. }),
            )) => Err(NativeKernelProviderFailure::Allocation),
            Err(NativeCandidateVerifierError::Provider(_)) => {
                Err(NativeKernelProviderFailure::Backend)
            }
        }
    }
}

impl NativeCandidatePhaseVerifier for NativeCandidateGpuVerifier {
    type ProviderError = NativeCandidateGpuVerifierError;

    fn binding(&self) -> &NativeCandidateVerifierBinding {
        &self.binding
    }

    #[implements("FR-1070-AC-16")]
    fn verify(
        &self,
        batch: &NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeCandidateVerifierError<Self::ProviderError>> {
        let result = self.verify_inner(batch);
        result.map_err(NativeCandidateVerifierError::Provider)
    }
}

impl NativeCandidateGpuVerifier {
    fn verify_inner(
        &self,
        batch: &NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeCandidateGpuVerifierError> {
        self.cancel.poll();
        if let Some(cause) = self.cancel.tripped() {
            return Err(GpuError::Cancelled(cause).into());
        }
        if batch.phase() != NativeCandidatePhase::Postcondition {
            return Err(NativeCandidateGpuVerifierError::UnsupportedPhase(
                batch.phase(),
            ));
        }
        if batch.rows().len() > self.max_rows.get() {
            return Err(NativeCandidateGpuVerifierError::RowLimit);
        }
        if batch.rows().is_empty() {
            let reply = NativeCandidatePhaseReply {
                phase: batch.phase(),
                outcomes: Vec::new(),
            };
            batch
                .validate_reply(&reply)
                .map_err(NativeCandidateGpuVerifierError::InvalidReply)?;
            return Ok(reply);
        }
        let count = u32::try_from(batch.rows().len())
            .map_err(|_| NativeCandidateGpuVerifierError::RowLimit)?;
        let launch = U32Launch {
            items: count,
            output_words: batch.rows().len(),
            parameter: 0,
        };
        launch.check_device_bytes(batch.rows().len(), self.max_device_bytes)?;
        self.binding
            .validate_batch(batch)
            .map_err(NativeCandidateGpuVerifierError::Binding)?;
        for row in batch.rows() {
            self.binding
                .layout()
                .validate_logical_row(&row.predecessor_state)
                .map_err(|cause| NativeCandidateGpuVerifierError::InvalidPackedRow {
                    row: row.ordinal.0,
                    state: "predecessor",
                    cause,
                })?;
            if let Some(candidate) = row.candidate_state.as_deref() {
                self.binding
                    .layout()
                    .validate_logical_row(candidate)
                    .map_err(|cause| NativeCandidateGpuVerifierError::InvalidPackedRow {
                        row: row.ordinal.0,
                        state: "candidate",
                        cause,
                    })?;
            }
        }
        let predicate = self.program(batch)?;
        let mut ranks = Vec::new();
        ranks.try_reserve_exact(batch.rows().len()).map_err(|_| {
            NativeCandidateGpuVerifierError::HostAllocation {
                rows: batch.rows().len(),
            }
        })?;
        for row in batch.rows() {
            let rank = row.bound_locals.get(predicate.local_index).copied().ok_or(
                NativeCandidateGpuVerifierError::MissingLocal {
                    row: row.ordinal.0,
                    slot: predicate.local_slot,
                },
            )?;
            if rank > U32_MAX_RANK {
                return Err(NativeCandidateGpuVerifierError::RankOutsideU32 { rank });
            }
            if rank >= predicate.domain_cardinality {
                return Err(NativeCandidateGpuVerifierError::RankOutsideDomain {
                    row: row.ordinal.0,
                });
            }
            ranks.push(
                u32::try_from(rank)
                    .map_err(|_| NativeCandidateGpuVerifierError::RankOutsideU32 { rank })?,
            );
        }

        // Reject device-memory limits before opening CUDA. This check has the
        // same input/output accounting used by dispatch and is still reported
        // as an operational provider failure.
        let launch = U32Launch {
            parameter: predicate.literal_rank,
            ..launch
        };

        let ptx = emit_predicate(predicate)
            .map_err(|_| NativeCandidateGpuVerifierError::InvalidModule)?;
        let device = GpuDevice::probe()?;
        let mut kernel = prepare_kernel(&device, &ptx, &self.cancel)?;
        let output = kernel.dispatch(&ranks, launch, self.max_device_bytes, &self.cancel)?;
        if output.len() != batch.rows().len() {
            return Err(NativeCandidateGpuVerifierError::InvalidOutput(output.len()));
        }
        let mut outcomes = Vec::new();
        outcomes
            .try_reserve_exact(output.len())
            .map_err(|_| NativeCandidateGpuVerifierError::HostAllocation { rows: output.len() })?;
        for (row_index, (row, value)) in batch.rows().iter().zip(output).enumerate() {
            let disposition = match value {
                0 => NativeCandidatePhaseDisposition::Rejected,
                1 => NativeCandidatePhaseDisposition::Accepted,
                _ => return Err(NativeCandidateGpuVerifierError::InvalidOutput(row_index)),
            };
            outcomes.push(NativeCandidatePhaseOutcome {
                parent: row.parent,
                ordinal: row.ordinal,
                disposition,
            });
        }
        let reply = NativeCandidatePhaseReply {
            phase: batch.phase(),
            outcomes,
        };
        batch
            .validate_reply(&reply)
            .map_err(NativeCandidateGpuVerifierError::InvalidReply)?;
        Ok(reply)
    }
}

#[derive(Clone, Copy)]
struct RankPredicate {
    local_index: usize,
    local_slot: u32,
    comparator: Comparator,
    domain_cardinality: u128,
    literal_rank: u32,
}

#[derive(Clone, Copy)]
enum Comparator {
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

impl Comparator {
    fn reverse(self) -> Self {
        match self {
            Self::Equal => Self::Equal,
            Self::NotEqual => Self::NotEqual,
            Self::Less => Self::Greater,
            Self::LessEqual => Self::GreaterEqual,
            Self::Greater => Self::Less,
            Self::GreaterEqual => Self::LessEqual,
        }
    }

    const fn ptx(self) -> &'static str {
        match self {
            Self::Equal => "eq",
            Self::NotEqual => "ne",
            Self::Less => "lt",
            Self::LessEqual => "le",
            Self::Greater => "gt",
            Self::GreaterEqual => "ge",
        }
    }
}

fn emit_predicate(predicate: RankPredicate) -> Result<CString, std::ffi::NulError> {
    CString::new(format!(
        r#".version 7.1
.target sm_86
.address_size 64
.visible .entry {entry}(.param .u64 input,.param .u64 output,.param .u32 items,.param .u32 parameter) {{
.reg .pred %p;
.reg .b32 %n,%block,%lane,%index,%value,%bound,%result;
.reg .b64 %input,%output,%offset;
ld.param.u32 %n,[items];
mov.u32 %block,%ctaid.x;
mov.u32 %lane,%tid.x;
mad.lo.u32 %index,%block,{block_threads},%lane;
setp.ge.u32 %p,%index,%n;
@%p bra END;
ld.param.u64 %input,[input];
ld.param.u64 %output,[output];
mul.wide.u32 %offset,%index,4;
add.u64 %input,%input,%offset;
add.u64 %output,%output,%offset;
ld.global.u32 %value,[%input];
ld.param.u32 %bound,[parameter];
setp.{compare}.u32 %p,%value,%bound;
selp.u32 %result,1,0,%p;
st.global.u32 [%output],%result;
END:
ret;
}}
"#,
        entry = ENTRY.to_str().expect("static PTX entry is UTF-8"),
        block_threads = U32_BLOCK_THREADS,
        compare = predicate.comparator.ptx(),
    ))
}

#[allow(unsafe_code)]
fn prepare_kernel(
    device: &GpuDevice,
    ptx: &CString,
    cancel: &Cancel,
) -> Result<PreparedU32Kernel, NativeCandidateGpuVerifierError> {
    // SAFETY: `emit_predicate` emits the fixed four-argument U32 ABI, guards
    // every padded thread before reads/writes, and writes exactly one result
    // word for each in-range row.
    unsafe { device.prepare_u32_kernel(ptx.as_c_str(), ENTRY, cancel) }
        .map_err(NativeCandidateGpuVerifierError::Device)
}
