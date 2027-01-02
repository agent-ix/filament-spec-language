// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retain the already selected result independently of its C1 row.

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
    saved: Vec<Value>,
}

#[derive(Default)]
enum ResultProjection {
    #[default]
    Unselected,
    Constants,
    Save,
}

impl CheckedResults {
    pub(super) fn accept(
        &mut self,
        source: &InvocationResults<'_>,
        rank: u128,
        result: Option<Value>,
    ) -> Result<ResultChoice, ExpansionFailure> {
        if let Some(value) = ScalarResult::bind(result.as_ref()) {
            return Ok(ResultChoice::Scalar(value));
        }
        if matches!(self.projection, ResultProjection::Unselected) {
            self.projection = match source {
                InvocationResults::Constants(_) => ResultProjection::Constants,
                _ => ResultProjection::Save,
            };
        }
        if matches!(self.projection, ResultProjection::Constants) {
            return Ok(ResultChoice::Rank(rank));
        }
        let value = result.ok_or_else(|| stop(BROKEN))?;
        let index = self.saved.len();
        self.saved
            .try_reserve(1)
            .map_err(|_| allocation::<Value>())?;
        self.saved.push(value);
        Ok(ResultChoice::Saved(index))
    }

    pub(super) fn value(
        &self,
        choice: ResultChoice,
        action: &ActionBinding<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<Option<Value>, ExpansionFailure> {
        let value = match choice {
            ResultChoice::Scalar(value) => return Ok(value.value()),
            ResultChoice::Saved(index) => self.saved.get(index).ok_or_else(|| stop(BROKEN))?,
            ResultChoice::Rank(rank) => match &self.projection {
                ResultProjection::Constants => {
                    let rank = usize::try_from(rank).map_err(|_| stop(BROKEN))?;
                    action
                        .prepared_frame()
                        .and_then(|frame| frame.results.as_ref())
                        .and_then(|constants| constants.get(rank))
                        .ok_or_else(|| stop(BROKEN))?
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
