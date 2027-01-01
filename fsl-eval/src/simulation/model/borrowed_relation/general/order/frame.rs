// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compact checked frame descriptors. Projection never evaluates a clause.

use super::super::rank_domain::{reserve_selected, FixedDomain, SharedDomain};
use super::*;

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum ScalarResult {
    None,
    Boolean(bool),
    Integer(i128),
    Float32(u32),
    Float64(u64),
}

impl ScalarResult {
    pub(super) fn bind(value: Option<&Value>) -> Option<Self> {
        match value {
            None => Some(Self::None),
            Some(Value::Boolean(value)) => Some(Self::Boolean(*value)),
            Some(Value::Integer(value)) => Some(Self::Integer(value.to_i128()?)),
            Some(Value::Float(value)) => Some(match value.width() {
                filament_exact::IeeeWidth::Binary32 => Self::Float32(value.bits() as u32),
                filament_exact::IeeeWidth::Binary64 => Self::Float64(value.bits()),
            }),
            _ => None,
        }
    }

    pub(super) fn value(self) -> Option<Value> {
        Some(match self {
            Self::None => return None,
            Self::Boolean(value) => Value::Boolean(value),
            Self::Integer(value) => Value::Integer(Integer::from(value)),
            Self::Float32(bits) => Value::Float(filament_exact::IeeeValue::binary32(bits)),
            Self::Float64(bits) => Value::Float(filament_exact::IeeeValue::binary64(bits)),
        })
    }
}

enum CheckedDomain {
    Scalar(Domain),
    Listed(Scratch<ScalarResult>),
    Shared(TicketArc<SharedDomain>),
    Selected {
        domain: Option<Domain>,
        _lease: StorageLease,
    },
}

impl CheckedDomain {
    fn bind(
        domain: &lowering::FrameDomain<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<Option<Self>, ExpansionFailure> {
        if let lowering::FrameDomain::Fixed(FixedDomain::Shared(owner)) = domain {
            return Ok(Some(Self::Shared(owner.clone())));
        }
        let captured = match &**domain {
            Domain::Boolean => Self::Scalar(Domain::Boolean),
            Domain::Binary64 => Self::Scalar(Domain::Binary64),
            Domain::Text(text) => Self::Scalar(Domain::Text(*text)),
            Domain::Int { lower, len } if lower.to_i128().is_some() => Self::Scalar(Domain::Int {
                lower: Integer::from(lower.to_i128().ok_or_else(|| stop(BROKEN))?),
                len: *len,
            }),
            value if matches!(domain, lowering::FrameDomain::Selected(_)) => {
                let Some(lease) = reserve_selected(value, eval)? else {
                    return Ok(None);
                };
                Self::Selected {
                    domain: None,
                    _lease: lease,
                }
            }
            Domain::Listed(list) => {
                let mut scalars = Scratch::default();
                for value in list {
                    let Some(value) = ScalarResult::bind(Some(value)) else {
                        return Ok(None);
                    };
                    scalars.push(value, eval)?;
                }
                Self::Listed(scalars)
            }
            _ => return Ok(None),
        };
        Ok(Some(captured))
    }

    fn nth(&self, index: u128, eval: &EvalContext<'_>) -> Result<Option<Value>, ExpansionFailure> {
        match self {
            Self::Scalar(domain)
            | Self::Selected {
                domain: Some(domain),
                ..
            } => domain.nth(index, eval).map_err(construction_stop),
            Self::Shared(owner) => owner.domain.nth(index, eval).map_err(construction_stop),
            Self::Listed(list) => Ok(list
                .get(usize::try_from(index).map_err(|_| stop(BROKEN))?)
                .and_then(|scalar| scalar.value())),
            Self::Selected { domain: None, .. } => Err(stop(BROKEN)),
        }
    }
}

enum CheckedRanks {
    All,
    Range { start: u128, len: u128 },
    Listed(Scratch<u128>),
}

struct CheckedDimension {
    values: CheckedDomain,
    allowed: CheckedRanks,
    optional: bool,
    radix: u128,
}

struct ResultChange {
    accepted_index: usize,
    result: ScalarResult,
}

struct ChoiceBits {
    block: u64,
    bits: u64,
}

pub(super) struct CheckedFrame {
    dimensions: Scratch<CheckedDimension>,
    unconditional: Range<u64>,
    choices: Scratch<ChoiceBits>,
    result_changes: Scratch<ResultChange>,
    accepted_count: usize,
}

impl CheckedFrame {
    pub(super) fn bind(
        frame: &Frame<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<Option<Self>, ExpansionFailure> {
        let mut dimensions = Scratch::default();
        for (dimension, &radix) in frame.dimensions.iter().zip(frame.radices.iter()) {
            let Some(values) = CheckedDomain::bind(&dimension.values, eval)? else {
                return Ok(None);
            };
            let allowed = match &dimension.allowed {
                frames::Allowed::All => CheckedRanks::All,
                frames::Allowed::Range { start, len } => CheckedRanks::Range {
                    start: *start,
                    len: *len,
                },
                frames::Allowed::Listed(indices) => {
                    let mut ranks = Scratch::default();
                    ranks.replace(indices.iter().copied(), eval)?;
                    CheckedRanks::Listed(ranks)
                }
            };
            dimensions.push(
                CheckedDimension {
                    values,
                    allowed,
                    optional: dimension.field.optional,
                    radix,
                },
                eval,
            )?;
        }
        Ok(Some(Self {
            dimensions,
            unconditional: 0..0,
            choices: Scratch::default(),
            result_changes: Scratch::default(),
            accepted_count: 0,
        }))
    }

    // Transfer the original membership-selected domain. The initial pass
    // used the same object for every accepted choice, including liveness.
    pub(super) fn take_domains(&mut self, frame: &mut Frame<'_>) -> Result<(), ExpansionFailure> {
        if self.dimensions.len() != frame.dimensions.len() {
            return Err(stop(BROKEN));
        }
        for (checked, original) in self
            .dimensions
            .as_mut_slice()
            .iter_mut()
            .zip(frame.dimensions.as_mut_slice())
        {
            if let CheckedDomain::Selected { domain: saved, .. } = &mut checked.values {
                let placeholder = lowering::FrameDomain::Selected(Domain::Boolean);
                let lowering::FrameDomain::Selected(domain) =
                    std::mem::replace(&mut original.values, placeholder)
                else {
                    return Err(stop(BROKEN));
                };
                *saved = Some(domain);
            }
        }
        Ok(())
    }

    pub(super) fn accept_all(&mut self, width: u64) {
        self.unconditional = 0..width;
    }

    pub(super) fn accept(
        &mut self,
        rank: u64,
        result: ScalarResult,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let block = rank / 64;
        let bit = 1_u64 << (rank % 64);
        if let Some(previous) = self
            .choices
            .as_mut_slice()
            .last_mut()
            .filter(|previous| previous.block == block)
        {
            debug_assert!(previous.bits < bit);
            previous.bits |= bit;
        } else {
            self.choices.push(ChoiceBits { block, bits: bit }, eval)?;
        }
        let previous = self
            .result_changes
            .last()
            .map_or(ScalarResult::None, |change| change.result);
        if previous != result {
            self.result_changes.push(
                ResultChange {
                    accepted_index: self.accepted_count,
                    result,
                },
                eval,
            )?;
        }
        self.accepted_count += 1;
        Ok(())
    }

    pub(super) fn accepted(&self) -> impl Iterator<Item = (u64, ScalarResult)> + '_ {
        let mut results = self.result_changes.iter().peekable();
        let mut result = ScalarResult::None;
        let checked = self
            .choices
            .iter()
            .flat_map(|block| {
                let mut bits = block.bits;
                std::iter::from_fn(move || {
                    if bits == 0 {
                        return None;
                    }
                    let digit = u64::from(bits.trailing_zeros());
                    bits &= bits - 1;
                    Some(block.block * 64 + digit)
                })
            })
            .enumerate()
            .map(move |(index, rank)| {
                if let Some(change) = results.next_if(|change| change.accepted_index == index) {
                    result = change.result;
                }
                (rank, result)
            });
        self.unconditional
            .clone()
            .map(|rank| (rank, ScalarResult::None))
            .chain(checked)
    }

    pub(super) fn write(
        &self,
        projection: Projection<'_>,
        choice: u64,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        values: &mut Scratch<FieldValue>,
        out: &mut RowBuffer,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        values.clear();
        let mut rank = u128::from(choice);
        for dimension in self.dimensions.iter().rev() {
            if dimension.radix == 0 {
                return Err(stop(BROKEN));
            }
            let digit = rank % dimension.radix;
            rank /= dimension.radix;
            let index = match &dimension.allowed {
                CheckedRanks::All if dimension.optional => digit.checked_sub(1),
                CheckedRanks::All => Some(digit),
                CheckedRanks::Range { start, len } if digit < *len => {
                    Some(start.checked_add(digit).ok_or_else(|| stop(BROKEN))?)
                }
                CheckedRanks::Listed(indices) => Some(
                    *indices
                        .get(usize::try_from(digit).map_err(|_| stop(BROKEN))?)
                        .ok_or_else(|| stop(BROKEN))?,
                ),
                _ => return Err(stop(BROKEN)),
            };
            let value = if let Some(index) = index {
                let value = dimension.values.nth(index, eval)?;
                FieldValue::Present(value.ok_or_else(|| stop(BROKEN))?)
            } else {
                FieldValue::Absent
            };
            values.push(value, eval)?;
        }
        if rank != 0 || projection.fields.len() != values.len() {
            return Err(stop(BROKEN));
        }
        let writes = projection
            .fields
            .iter()
            .zip(values.iter().rev())
            .map(|(field, value)| RowUpdate::Field {
                population: &field.population,
                object: &field.object,
                field: &field.declaration,
                value,
            });
        let updates = projection
            .membership
            .iter()
            .map(MembershipEdit::update)
            .chain(writes);
        let count = projection
            .membership
            .len()
            .checked_add(projection.fields.len())
            .ok_or_else(|| stop(BROKEN))?;
        checked_write_sequence(&relation.layout, parent, updates, count, out, eval)
    }
}
