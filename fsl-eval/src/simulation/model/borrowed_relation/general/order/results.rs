// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retain the already selected result independently of its C1 row.

use super::super::rank_domain::reserve_selected;
use super::frame::ScalarResult;
use super::*;

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum ResultChoice {
    Scalar(ScalarResult),
    Rank(u128),
    Saved(usize),
}

impl ResultChoice {
    pub(super) const UNIT: Self = Self::Scalar(ScalarResult::None);
}

#[derive(Default)]
pub(super) struct CheckedResults {
    projection: ResultProjection,
    saved: Scratch<SavedValue>,
}

#[derive(Default)]
enum ResultProjection {
    #[default]
    Unselected,
    Constants,
    Domain {
        domain: Option<Domain>,
        _lease: StorageLease,
    },
    Save,
}

struct SavedValue {
    value: Value,
    _lease: StorageLease,
}

impl CheckedResults {
    pub(super) fn accept(
        &mut self,
        source: &InvocationResults<'_>,
        rank: u128,
        result: Option<Value>,
        capacity: &mut StageCapacity<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<ResultChoice, ExpansionFailure> {
        if let Some(value) = ScalarResult::bind(result.as_ref()) {
            return Ok(ResultChoice::Scalar(value));
        }
        if matches!(self.projection, ResultProjection::Unselected) {
            self.projection = match source {
                InvocationResults::Constants(_) => ResultProjection::Constants,
                InvocationResults::Enumerated(domain) => {
                    match reserve_selected(domain, capacity, eval)? {
                        Some(lease) => ResultProjection::Domain {
                            domain: None,
                            _lease: lease,
                        },
                        None => ResultProjection::Save,
                    }
                }
                _ => ResultProjection::Save,
            };
        }
        if matches!(
            self.projection,
            ResultProjection::Constants | ResultProjection::Domain { .. }
        ) {
            return Ok(ResultChoice::Rank(rank));
        }
        let value = result.ok_or_else(|| stop(BROKEN))?;
        let bytes = value
            .checked_retained_bytes(eval.bounds())
            .map_err(ExpansionFailure::from_stop)?;
        let resident = bytes.saturating_sub(std::mem::size_of::<Value>());
        capacity.add(0, resident as u128)?;
        let _lease = eval
            .builder()
            .reserve(resident as u64)
            .map_err(ExpansionFailure::from_stop)?;
        let index = self.saved.len();
        capacity.push(&mut self.saved, SavedValue { value, _lease }, false, eval)?;
        Ok(ResultChoice::Saved(index))
    }

    pub(super) fn finish(
        &mut self,
        source: &mut Option<InvocationResults<'_>>,
    ) -> Result<(), ExpansionFailure> {
        if let ResultProjection::Domain { domain, .. } = &mut self.projection {
            let Some(InvocationResults::Enumerated(selected)) = source.take() else {
                return Err(stop(BROKEN));
            };
            *domain = Some(selected);
        }
        Ok(())
    }

    pub(super) fn value(
        &self,
        choice: ResultChoice,
        action: &ActionBinding<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<Option<Value>, ExpansionFailure> {
        let value = match choice {
            ResultChoice::Scalar(value) => return Ok(value.value()),
            ResultChoice::Saved(index) => &self.saved.get(index).ok_or_else(|| stop(BROKEN))?.value,
            ResultChoice::Rank(rank) => match &self.projection {
                ResultProjection::Constants => {
                    let rank = usize::try_from(rank).map_err(|_| stop(BROKEN))?;
                    action
                        .prepared_frame()
                        .and_then(|frame| frame.results.as_ref())
                        .and_then(|constants| constants.get(rank))
                        .ok_or_else(|| stop(BROKEN))?
                }
                ResultProjection::Domain {
                    domain: Some(domain),
                    ..
                } => {
                    return domain
                        .nth(rank, eval)
                        .map_err(construction_stop)?
                        .map(Some)
                        .ok_or_else(|| stop(BROKEN));
                }
                _ => return Err(stop(BROKEN)),
            },
        };
        value
            .checked_copy(eval.bounds())
            .map(Some)
            .map_err(ExpansionFailure::from_stop)
    }
}
