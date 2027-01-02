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

pub(super) fn replays_inline(domain: &Domain) -> bool {
    match domain {
        Domain::Boolean | Domain::Binary64 => true,
        Domain::Int { lower, len } => lower.to_i128().is_some_and(|lower| {
            u64::try_from(len.saturating_sub(1))
                .ok()
                .is_some_and(|offset| lower.checked_add(i128::from(offset)).is_some())
        }),
        Domain::Listed(values) => values
            .iter()
            .all(|value| ScalarResult::bind(Some(value)).is_some()),
        _ => false,
    }
}

impl CheckedDomain {
    fn bind(
        domain: &lowering::FrameDomain<'_>,
        capacity: &mut StageCapacity<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<Option<Self>, ExpansionFailure> {
        if !replays_inline(domain) {
            return Ok(None);
        }
        if let lowering::FrameDomain::Fixed(FixedDomain::Shared(owner)) = domain {
            return Ok(Some(Self::Shared(owner.clone())));
        }
        let captured = match &**domain {
            Domain::Boolean => Self::Scalar(Domain::Boolean),
            Domain::Binary64 => Self::Scalar(Domain::Binary64),
            Domain::Int { lower, len } if lower.to_i128().is_some() => Self::Scalar(Domain::Int {
                lower: Integer::from(lower.to_i128().ok_or_else(|| stop(BROKEN))?),
                len: *len,
            }),
            value if matches!(domain, lowering::FrameDomain::Selected(_)) => {
                let Some(lease) = reserve_selected(value, capacity, eval)? else {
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
                    capacity.push(&mut scalars, value, false, eval)?;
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
    result: ResultChoice,
}

struct ChoiceBits {
    block: u64,
    bits: u64,
}

pub(super) struct CheckedFrame {
    dimensions: Scratch<CheckedDimension>,
    unconditional: Range<u64>,
    choices: Scratch<ChoiceBits>,
    boolean_results: Option<Scratch<u64>>,
    result_changes: Scratch<ResultChange>,
    accepted_count: usize,
}

impl CheckedFrame {
    pub(super) fn bind(
        frame: &Frame<'_>,
        boolean_result: bool,
        capacity: &mut StageCapacity<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<Option<Self>, ExpansionFailure> {
        let prior = *capacity.usage;
        let bound = Self::bind_inner(frame, boolean_result, capacity, eval)?;
        if bound.is_none() {
            capacity.restore(prior)?;
        }
        Ok(bound)
    }

    fn bind_inner(
        frame: &Frame<'_>,
        boolean_result: bool,
        capacity: &mut StageCapacity<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<Option<Self>, ExpansionFailure> {
        let mut dimensions = Scratch::default();
        for (dimension, &radix) in frame.dimensions.iter().zip(frame.radices.iter()) {
            let Some(values) = CheckedDomain::bind(&dimension.values, capacity, eval)? else {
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
                    capacity.reserve(&mut ranks, indices.len(), false, eval)?;
                    ranks.replace(indices.iter().copied(), eval)?;
                    CheckedRanks::Listed(ranks)
                }
            };
            capacity.push(
                &mut dimensions,
                CheckedDimension {
                    values,
                    allowed,
                    optional: dimension.field.optional,
                    radix,
                },
                false,
                eval,
            )?;
        }
        Ok(Some(Self {
            dimensions,
            unconditional: 0..0,
            choices: Scratch::default(),
            boolean_results: boolean_result.then(Scratch::default),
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
        result: ResultChoice,
        capacity: &mut StageCapacity<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let block = rank / 64;
        let bit = 1_u64 << (rank % 64);
        let new_block = if let Some(previous) = self
            .choices
            .as_mut_slice()
            .last_mut()
            .filter(|previous| previous.block == block)
        {
            debug_assert!(previous.bits < bit);
            previous.bits |= bit;
            false
        } else {
            capacity.push(
                &mut self.choices,
                ChoiceBits { block, bits: bit },
                false,
                eval,
            )?;
            true
        };
        if let Some(masks) = &mut self.boolean_results {
            let ResultChoice::Scalar(ScalarResult::Boolean(value)) = result else {
                return Err(stop(BROKEN));
            };
            let truth = if value { bit } else { 0 };
            if new_block {
                capacity.push(masks, truth, false, eval)?;
            } else {
                *masks
                    .as_mut_slice()
                    .last_mut()
                    .ok_or_else(|| stop(BROKEN))? |= truth;
            }
            return Ok(());
        }
        let previous = self
            .result_changes
            .last()
            .map_or(ResultChoice::UNIT, |change| change.result);
        if previous != result {
            capacity.push(
                &mut self.result_changes,
                ResultChange {
                    accepted_index: self.accepted_count,
                    result,
                },
                false,
                eval,
            )?;
        }
        self.accepted_count += 1;
        Ok(())
    }

    pub(super) fn accepted(&self) -> impl Iterator<Item = (u64, ResultChoice)> + '_ {
        let mut results = self.result_changes.iter().peekable();
        let mut result = ResultChoice::UNIT;
        let checked = self
            .choices
            .iter()
            .enumerate()
            .flat_map(|(index, block)| {
                let mut bits = block.bits;
                let truth = self.boolean_results.as_ref().map(|masks| masks[index]);
                std::iter::from_fn(move || {
                    if bits == 0 {
                        return None;
                    }
                    let digit = u64::from(bits.trailing_zeros());
                    bits &= bits - 1;
                    Some((
                        block.block * 64 + digit,
                        truth.map(|mask| mask & (1_u64 << digit) != 0),
                    ))
                })
            })
            .enumerate()
            .map(move |(index, (rank, boolean))| {
                if let Some(value) = boolean {
                    return (rank, ResultChoice::Scalar(ScalarResult::Boolean(value)));
                }
                if let Some(change) = results.next_if(|change| change.accepted_index == index) {
                    result = change.result;
                }
                (rank, result)
            });
        self.unconditional
            .clone()
            .map(|rank| (rank, ResultChoice::UNIT))
            .chain(checked)
    }

    pub(super) fn write(
        &self,
        projection: Projection<'_>,
        choice: u64,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        values: &mut Scratch<FieldValue>,
        out: &mut CheckedRowBuffer,
        eval: &EvalContext<'_>,
        admit_payload: impl FnMut(usize, usize) -> Result<(), ExpansionFailure>,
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
        let written = checked_write_sequence(
            &relation.layout,
            parent,
            updates,
            count,
            out,
            eval,
            admit_payload,
        );
        values.clear();
        written
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ix_trace_rs::trace("TC-1169", "FR-1070-AC-15", "FR-1097-AC-9")]
    fn wider_values_decline_generated_replay_before_admission() {
        crate::simulation::test_route::with_ctx(|eval| {
            let text = Value::string(&"x".repeat(4096), eval.bounds(), eval.builder()).unwrap();
            assert!(!CheckedResults::replays_without_copy(Some(&text)));
            let domain = lowering::FrameDomain::Selected(Domain::Listed(vec![text]));
            let mut usage = ResidentUsage::default();
            let mut capacity = StageCapacity {
                usage: &mut usage,
                resize: &mut |_| panic!("a variable value cannot request a generated replay frame"),
            };
            let before = eval.builder().live();
            assert!(CheckedDomain::bind(&domain, &mut capacity, eval)
                .unwrap()
                .is_none());
            assert_eq!(eval.builder().live(), before);
            assert_eq!(usage, ResidentUsage::default());
        });
    }

    #[test]
    #[ix_trace_rs::trace("FR-1070-AC-14", "FR-1097-AC-9")]
    fn alternating_boolean_choices_fit_two_kibibytes_of_descriptor_storage() {
        let bounds = crate::simulation::test_route::bounds();
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 2 * 1024);
        let eval = EvalContext::route_root_with_owner(&bounds, storage);
        let frame = Frame {
            dimensions: Scratch::default(),
            radices: Scratch::default(),
            references: Scratch::default(),
        };
        let mut capacity = StageCapacity {
            usage: &mut ResidentUsage::default(),
            resize: &mut |_| Ok(()),
        };
        let mut checked = CheckedFrame::bind(&frame, true, &mut capacity, &eval)
            .unwrap()
            .unwrap();
        // Holes make the original candidate rank differ from the accepted
        // index. Both false and true must survive across the block boundaries.
        let expected = (0..2049).map(|index| {
            let rank = index + index / 3;
            (
                rank,
                ResultChoice::Scalar(ScalarResult::Boolean(index % 2 != 0)),
            )
        });
        for (rank, result) in expected.clone() {
            checked.accept(rank, result, &mut capacity, &eval).unwrap();
        }
        assert!(checked.result_changes.is_empty());
        assert!(checked.accepted().eq(expected));
    }
}
