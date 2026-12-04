// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's symbolic clock region and its time successor (FR-922
//! "Behavior", FR-921).
//!
//! Written independently of the producer's region in `fsl-analyze`: here a
//! region is one `(integer part, fraction rank, saturated)` cell per clock,
//! with rank 0 for a zero fraction and ranks compacted to `1..=K`. The only
//! thing shared with the producer is the wire type [`ClockPlace`].

use crate::ClockPlace;
use filament_exact::{Integer, Rational};
use ix_trace_rs::implements;
use num_bigint::BigInt;
use num_integer::Integer as _;
use num_traits::ToPrimitive;

/// One clock's cell.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Cell {
    /// The integer part; the cap when saturated.
    whole: u64,
    /// 0 for a zero fraction (or a saturated clock), else the fraction rank.
    rank: u32,
    saturated: bool,
}

/// A clock region of the checker.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CheckerRegion {
    /// Each clock's cap: its largest compared constant plus one.
    caps: Vec<u64>,
    cells: Vec<Cell>,
}

impl CheckerRegion {
    /// Borrow the original cap inventory without staging a second region.
    pub(super) fn caps(&self) -> &[u64] {
        &self.caps
    }

    /// One original place without allocating the complete coordinate vector.
    pub(super) fn place(&self, index: usize) -> Option<ClockPlace> {
        self.cells.get(index).map(|cell| {
            if cell.saturated {
                ClockPlace::Saturated
            } else if cell.rank == 0 {
                ClockPlace::Integer(cell.whole)
            } else {
                ClockPlace::Open {
                    integer: cell.whole,
                    class: cell.rank,
                }
            }
        })
    }

    /// Whole-cell same-grid projection, optionally adding a fresh private zero
    /// coordinate. No representative valuation or closure corner is constructed.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FR-204-AC-45")]
    pub(super) fn project_prefix_with_budget(
        &self,
        caps: &[u64],
        append_zero: bool,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Option<Self>, fsl_eval::simulation::model::ModelKeyError> {
        use crate::probability_certificate::ModelKeyScope;
        let scope = ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            budget,
            cancel,
        );
        scope.work(caps.len())?;
        if caps.len() > self.cells.len()
            || caps.contains(&0)
            || self
                .caps
                .iter()
                .zip(caps)
                .any(|(native, source)| native < source)
        {
            return Ok(None);
        }
        let len = caps
            .len()
            .checked_add(usize::from(append_zero))
            .ok_or(fsl_eval::simulation::model::ModelKeyError::SizeOverflow)?;
        let mut output_caps = scope.vector(len)?;
        let mut cells = scope.vector(len)?;
        let mut ranks = scope.vector::<u32>(caps.len())?;
        for (cell, cap) in self.cells.iter().zip(caps) {
            scope.work(1)?;
            output_caps.push(*cap);
            let saturated =
                cell.saturated || cell.whole > cap - 1 || (cell.whole == cap - 1 && cell.rank > 0);
            let projected = if saturated {
                Cell {
                    whole: *cap,
                    rank: 0,
                    saturated: true,
                }
            } else {
                *cell
            };
            if projected.rank > 0 {
                let mut at = 0;
                while at < ranks.len() {
                    scope.work(1)?;
                    if ranks[at] >= projected.rank {
                        break;
                    }
                    at += 1;
                }
                if ranks.get(at) != Some(&projected.rank) {
                    ranks.insert(at, projected.rank);
                }
            }
            cells.push(projected);
        }
        for cell in &mut cells {
            if cell.rank > 0 {
                let mut at = 0;
                loop {
                    scope.work(1)?;
                    match ranks.get(at) {
                        Some(rank) if *rank == cell.rank => break,
                        Some(_) => at += 1,
                        None => return Ok(None),
                    }
                }
                cell.rank = u32::try_from(at + 1)
                    .map_err(|_| fsl_eval::simulation::model::ModelKeyError::SizeOverflow)?;
            }
        }
        if append_zero {
            output_caps.push(2);
            cells.push(Cell {
                whole: 0,
                rank: 0,
                saturated: false,
            });
        }
        Ok(Some(Self {
            caps: output_caps,
            cells,
        }))
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn zero_with_budget(
        caps: &[u64],
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Option<Self>, fsl_eval::simulation::model::ModelKeyError> {
        let scope = crate::probability_certificate::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            budget,
            cancel,
        );
        scope.work(caps.len())?;
        if caps.contains(&0) {
            return Ok(None);
        }
        let mut output = scope.vector(caps.len())?;
        output.extend_from_slice(caps);
        let mut cells = scope.vector(caps.len())?;
        cells.resize(
            caps.len(),
            Cell {
                whole: 0,
                rank: 0,
                saturated: false,
            },
        );
        Ok(Some(Self {
            caps: output,
            cells,
        }))
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn clone_with_budget(
        &self,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        let scope = crate::probability_certificate::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            budget,
            cancel,
        );
        scope.work(self.cells.len())?;
        let mut caps = scope.vector(self.caps.len())?;
        caps.extend_from_slice(&self.caps);
        let mut cells = scope.vector(self.cells.len())?;
        cells.extend_from_slice(&self.cells);
        Ok(Self { caps, cells })
    }

    #[implements("FR-204-AC-45", "FR-922-AC-1")]
    pub(super) fn successor_with_budget(
        &self,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        let scope = crate::probability_certificate::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            budget,
            cancel,
        );
        scope.work(self.cells.len())?;
        scope.reserve(
            self.caps
                .len()
                .checked_mul(std::mem::size_of::<u64>())
                .and_then(|caps| {
                    self.cells
                        .len()
                        .checked_mul(std::mem::size_of::<Cell>() + std::mem::size_of::<u32>())
                        .and_then(|cells| caps.checked_add(cells))
                })
                .ok_or(fsl_eval::simulation::model::ModelKeyError::SizeOverflow)?,
        )?;
        Ok(self.successor())
    }

    #[implements("FR-204-AC-45", "FR-922-AC-14")]
    pub(super) fn reset_with_budget(
        &self,
        clock: usize,
        value: u64,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Option<Self>, fsl_eval::simulation::model::ModelKeyError> {
        let scope = crate::probability_certificate::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            budget,
            cancel,
        );
        scope.work(self.cells.len())?;
        if clock >= self.cells.len() {
            return Ok(None);
        }
        scope.reserve(
            self.caps
                .len()
                .checked_mul(std::mem::size_of::<u64>())
                .and_then(|caps| {
                    self.cells
                        .len()
                        .checked_mul(std::mem::size_of::<Cell>() + std::mem::size_of::<u32>())
                        .and_then(|cells| caps.checked_add(cells))
                })
                .ok_or(fsl_eval::simulation::model::ModelKeyError::SizeOverflow)?,
        )?;
        Ok(Some(self.reset(clock, value)))
    }

    /// The original region representative, with its fixed-width numerator and
    /// denominator computed before constructing the exact rational payloads.
    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn representative_with_budget(
        &self,
        scale: u64,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Option<Vec<Rational>>, fsl_eval::simulation::model::ModelKeyError> {
        let scope = crate::probability_certificate::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            budget,
            cancel,
        );
        scope.work(self.cells.len().saturating_add(1))?;
        if scale == 0 {
            return Ok(None);
        }
        let parts = u128::from(self.cells.iter().map(|cell| cell.rank).max().unwrap_or(0)) + 1;
        let denominator = parts * u128::from(scale);
        let mut values = scope.vector(self.cells.len())?;
        for (cell, cap) in self.cells.iter().zip(&self.caps) {
            scope.work(1)?;
            let numerator = if cell.saturated {
                u128::from(*cap) * parts
            } else {
                u128::from(cell.whole) * parts + u128::from(cell.rank)
            };
            let numerator = i128::try_from(numerator)
                .map_err(|_| fsl_eval::simulation::model::ModelKeyError::SizeOverflow)?;
            let denominator = i128::try_from(denominator)
                .map_err(|_| fsl_eval::simulation::model::ModelKeyError::SizeOverflow)?;
            // u64 clock bounds times at most u32::MAX+1 fraction parts fit
            // i128; the original exact owner keeps these integers inline.
            let numerator = Integer::from(numerator);
            let denominator = Integer::from(denominator);
            scope.integer(&numerator)?;
            scope.integer(&denominator)?;
            let Ok(value) = Rational::new(numerator, denominator) else {
                return Ok(None);
            };
            values.push(value);
        }
        Ok(Some(values))
    }

    /// The ordinary successor delay from this owner's representative. Its
    /// closest positive boundary is one fraction part away; an integer place
    /// selects the existing halfway point before that boundary.
    #[implements("FR-204-AC-45", "FR-877-AC-10")]
    pub(super) fn representative_delay_with_budget(
        &self,
        scale: u64,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Option<Rational>, fsl_eval::simulation::model::ModelKeyError> {
        let scope = crate::probability_certificate::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            budget,
            cancel,
        );
        scope.work(self.cells.len().saturating_add(1))?;
        if scale == 0 || self.live().next().is_none() {
            return Ok(None);
        }
        let parts = u128::from(self.live().map(|cell| cell.rank).max().unwrap_or(0)) + 1;
        let denominator = u128::from(scale)
            * parts
            * if self.live().any(|cell| cell.rank == 0) {
                2
            } else {
                1
            };
        let denominator = i128::try_from(denominator)
            .map_err(|_| fsl_eval::simulation::model::ModelKeyError::SizeOverflow)?;
        let numerator = Integer::one();
        let denominator = Integer::from(denominator);
        scope.integer(&numerator)?;
        scope.integer(&denominator)?;
        Ok(Rational::new(numerator, denominator).ok())
    }

    /// Project exact current LIVE coordinates on the original LCD grid.
    #[implements("FR-920-AC-2", "FR-877-AC-10", "FR-921-AC-33")]
    pub(super) fn from_valuation(values: &[Rational], caps: &[u64], scale: u64) -> Option<Self> {
        if values.len() != caps.len() || scale == 0 || caps.contains(&0) {
            return None;
        }
        let mut parts = Vec::with_capacity(values.len());
        let mut ranks = Vec::new();
        for (value, cap) in values.iter().zip(caps) {
            let scaled = value.mul(&Rational::from_integer(Integer::from(scale)));
            let (whole, rest) = scaled
                .numerator()
                .as_big()
                .div_mod_floor(scaled.denominator().as_big());
            let saturated = scaled > Rational::from_integer(Integer::from(cap - 1));
            let fraction =
                Rational::new(Integer::from_big(rest), scaled.denominator().clone()).ok()?;
            if !saturated && !fraction.is_zero() {
                ranks.push(fraction.clone());
            }
            parts.push((whole, fraction, saturated));
        }
        ranks.sort();
        ranks.dedup();
        let mut places = Vec::with_capacity(values.len());
        for (whole, fraction, saturated) in parts {
            places.push(if saturated {
                ClockPlace::Saturated
            } else if fraction.is_zero() {
                ClockPlace::Integer(whole.to_u64()?)
            } else {
                ClockPlace::Open {
                    integer: whole.to_u64()?,
                    class: u32::try_from(ranks.binary_search(&fraction).ok()?.checked_add(1)?)
                        .ok()?,
                }
            });
        }
        Self::from_places(caps, &places)
    }

    /// One exact point in the actual region; source guards are read here,
    /// never at a closure corner. SAT uses its cap, strictly above M.
    #[implements("FR-877-AC-10", "FR-921-AC-33")]
    pub(super) fn representative(&self, scale: u64) -> Option<Vec<Rational>> {
        if scale == 0 {
            return None;
        }
        let classes = self.cells.iter().map(|cell| cell.rank).max().unwrap_or(0);
        let parts = BigInt::from(classes) + BigInt::from(1_u8);
        self.cells
            .iter()
            .zip(&self.caps)
            .map(|(cell, cap)| {
                let numerator = if cell.saturated {
                    BigInt::from(*cap) * &parts
                } else {
                    BigInt::from(cell.whole) * &parts + BigInt::from(cell.rank)
                };
                Rational::new(
                    Integer::from_big(numerator),
                    Integer::from_big(&parts * BigInt::from(scale)),
                )
                .ok()
            })
            .collect()
    }

    /// The region of the given places, or `None` when a place is outside its
    /// cap or the ranks are not `1..=K` without a gap.
    #[implements("FR-920-AC-2", "FR-877-AC-10")]
    pub(super) fn from_places(caps: &[u64], places: &[ClockPlace]) -> Option<Self> {
        if caps.len() != places.len() {
            return None;
        }
        let mut cells = Vec::with_capacity(caps.len());
        for (place, cap) in places.iter().zip(caps) {
            cells.push(match *place {
                ClockPlace::Integer(whole) if whole < *cap => Cell {
                    whole,
                    rank: 0,
                    saturated: false,
                },
                ClockPlace::Open { integer, class }
                    if class >= 1 && integer.checked_add(2).is_some_and(|end| end <= *cap) =>
                {
                    Cell {
                        whole: integer,
                        rank: class,
                        saturated: false,
                    }
                }
                ClockPlace::Saturated => Cell {
                    whole: *cap,
                    rank: 0,
                    saturated: true,
                },
                _ => return None,
            });
        }
        let region = Self {
            caps: caps.to_vec(),
            cells,
        };
        let mut compact = region.clone();
        compact.renumber();
        (compact == region).then_some(region)
    }

    /// The places of the clocks, in clock order.
    pub(super) fn places(&self) -> Vec<ClockPlace> {
        self.cells
            .iter()
            .map(|cell| {
                if cell.saturated {
                    ClockPlace::Saturated
                } else if cell.rank == 0 {
                    ClockPlace::Integer(cell.whole)
                } else {
                    ClockPlace::Open {
                        integer: cell.whole,
                        class: cell.rank,
                    }
                }
            })
            .collect()
    }

    /// Whether every clock is saturated: time passes and the region stays.
    pub(super) fn is_unbounded(&self) -> bool {
        self.cells.iter().all(|cell| cell.saturated)
    }

    /// Append a fresh race clock whose largest compared draw is `cap - 1`.
    #[implements("FR-204-AC-9")]
    pub(super) fn with_race_clock(&self, cap: u64) -> Option<Self> {
        if cap == 0 {
            return None;
        }
        Some(self.clone().append_race_clock(cap))
    }

    /// The same native race-clock append with original caller admission before
    /// either enlarged vector is allocated.
    #[allow(
        dead_code,
        reason = "its callers are the long-run planner's ready-frame items that no route calls yet"
    )]
    #[implements("FR-204-AC-9", "FR-204-AC-45")]
    pub(super) fn with_race_clock_with_budget(
        &self,
        cap: u64,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Option<Self>, fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        let scope = crate::probability_certificate::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            budget,
            cancel,
        );
        scope.poll()?;
        if cap == 0 {
            return Ok(None);
        }
        scope.work(self.cells.len())?;
        let mut caps = scope.vector(
            self.caps
                .len()
                .checked_add(1)
                .ok_or(ModelKeyError::SizeOverflow)?,
        )?;
        caps.extend_from_slice(&self.caps);
        let mut cells = scope.vector(
            self.cells
                .len()
                .checked_add(1)
                .ok_or(ModelKeyError::SizeOverflow)?,
        )?;
        cells.extend_from_slice(&self.cells);
        Ok(Some(Self { caps, cells }.append_race_clock(cap)))
    }

    #[implements("FR-204-AC-9")]
    fn append_race_clock(mut self, cap: u64) -> Self {
        self.caps.push(cap);
        self.cells.push(Cell {
            whole: 0,
            rank: 0,
            saturated: false,
        });
        self
    }

    /// Remove the race clock before the graph key is written.
    pub(super) fn without_race_clock(&self) -> Option<Self> {
        let mut region = self.clone();
        region.cells.pop()?;
        region.caps.pop()?;
        region.renumber();
        Some(region)
    }

    /// Whether the time class fixes an instant instead of an open interval.
    pub(super) fn instant(&self) -> bool {
        self.live().any(|cell| cell.rank == 0)
    }

    /// The timer's integer reading, when this class fixes it exactly.
    pub(super) fn race_integer(&self) -> Option<u64> {
        let timer = self.cells.last()?;
        (!timer.saturated && timer.rank == 0).then_some(timer.whole)
    }

    /// An ordered grid representative of these cells. The grid represents a
    /// chosen symbolic class; it does not select which classes exist.
    #[implements("FR-204-AC-9", "FR-204-AC-11")]
    pub(super) fn packed(&self, subdivisions: u64) -> Option<Vec<u64>> {
        self.cells
            .iter()
            .zip(&self.caps)
            .map(|(cell, cap)| {
                if u64::from(cell.rank) >= subdivisions {
                    return None;
                }
                if cell.saturated {
                    cap.checked_mul(subdivisions)
                } else {
                    cell.whole
                        .checked_mul(subdivisions)?
                        .checked_add(u64::from(cell.rank))
                }
            })
            .collect()
    }

    /// Choose a concrete common delay from `before` into this symbolic
    /// class. The bounds come from every clock, including the race clock.
    #[implements("FR-202-AC-8", "FR-204-AC-9")]
    pub(super) fn delay_from(&self, before: &[Rational], scale: u64) -> Option<Rational> {
        if before.len() != self.cells.len() || scale == 0 {
            return None;
        }
        let unit = Rational::from_integer(Integer::from(scale));
        let mut lower = Rational::from_integer(Integer::from(0_u64));
        let mut lower_open = false;
        let mut upper: Option<(Rational, bool)> = None;
        for ((cell, cap), value) in self.cells.iter().zip(&self.caps).zip(before) {
            let (left, left_open, right) = if cell.saturated {
                (cap.checked_sub(1)?, true, None)
            } else if cell.rank == 0 {
                (cell.whole, false, Some((cell.whole, false)))
            } else {
                (cell.whole, true, Some((cell.whole.checked_add(1)?, true)))
            };
            let left = Rational::from_integer(Integer::from(left))
                .div(&unit)?
                .sub(value);
            if left > lower {
                lower = left;
                lower_open = left_open;
            } else if left == lower {
                lower_open |= left_open;
            }
            if let Some((right, open)) = right {
                let right = Rational::from_integer(Integer::from(right))
                    .div(&unit)?
                    .sub(value);
                match &mut upper {
                    Some((current, current_open)) if *current == right => *current_open |= open,
                    Some((current, current_open)) if right < *current => {
                        *current = right;
                        *current_open = open;
                    }
                    None => upper = Some((right, open)),
                    _ => {}
                }
            }
        }
        let delay = match upper {
            Some((upper, upper_open))
                if upper < lower || upper == lower && (lower_open || upper_open) =>
            {
                return None
            }
            Some((upper, _)) if lower_open => lower
                .add(&upper)
                .div(&Rational::from_integer(2_u64.into()))?,
            _ if !lower_open => lower,
            None => lower.add(&Rational::from_integer(1_u64.into())),
            Some(_) => return None,
        };
        let values = before
            .iter()
            .map(|value| value.add(&delay))
            .collect::<Vec<_>>();
        (Self::from_valuation(&values, &self.caps, scale)? == *self).then_some(delay)
    }

    /// The integer vertices of the closure, derived from this checker's
    /// independently ranked cells.
    #[implements("FR-922-AC-5")]
    pub(super) fn closure_vertices(&self) -> Vec<Vec<u64>> {
        let open_ranks = self
            .cells
            .iter()
            .filter(|cell| !cell.saturated && cell.rank > 0)
            .map(|cell| cell.rank)
            .max()
            .unwrap_or(0);
        (0..=open_ranks)
            .map(|split| {
                self.cells
                    .iter()
                    .map(|cell| {
                        if cell.saturated {
                            // The cap encodes saturation above the largest
                            // comparison; its closure starts one unit below.
                            cell.whole.saturating_sub(1)
                        } else if cell.rank > 0 && cell.rank > split {
                            cell.whole + 1
                        } else {
                            cell.whole
                        }
                    })
                    .collect()
            })
            .collect()
    }

    /// Find a closure vertex one elapsed unit beyond the offered vertex,
    /// preserving saturated coordinates. Source-law admission is separate.
    #[implements("FR-922-AC-13")]
    pub(super) fn unit_corner(&self, before: &[u64]) -> Option<Vec<u64>> {
        let vertices = self.closure_vertices();
        if !vertices.iter().any(|vertex| vertex == before) {
            return None;
        }
        vertices.into_iter().find(|after| {
            self.cells
                .iter()
                .zip(before)
                .zip(after)
                .all(|((cell, left), right)| {
                    if cell.saturated {
                        left == right
                    } else {
                        right.checked_sub(*left) == Some(1)
                    }
                })
        })
    }

    /// Independently retain the actual immediate time successor only when the
    /// same vertex belongs to both closure simplices.
    #[implements("FR-922-AC-13")]
    pub(super) fn successor_at_corner(&self, vertex: &[u64]) -> Option<Self> {
        let next = self.successor();
        let shared = [self, &next].iter().all(|region| {
            region
                .closure_vertices()
                .iter()
                .any(|candidate| candidate == vertex)
        });
        shared.then_some(next)
    }

    fn live(&self) -> impl Iterator<Item = &Cell> {
        self.cells.iter().filter(|cell| !cell.saturated)
    }

    /// The region first reached by any positive delay.
    #[implements("FR-922-AC-1")]
    #[implements("FR-877-AC-10")]
    pub(super) fn successor(&self) -> Self {
        let mut next = self.clone();
        let at_integer = self.live().any(|cell| cell.rank == 0);
        let top = self.live().map(|cell| cell.rank).max().unwrap_or(0);
        for (index, cell) in next.cells.iter_mut().enumerate() {
            if cell.saturated {
                continue;
            }
            if at_integer {
                if cell.rank == 0 {
                    if cell.whole == self.caps[index].saturating_sub(1) {
                        cell.whole = self.caps[index];
                        cell.saturated = true;
                    } else {
                        cell.rank = 1;
                    }
                } else {
                    cell.rank += 1;
                }
            } else if top > 0 && cell.rank == top {
                if cell.whole + 1 == self.caps[index] {
                    *cell = Cell {
                        whole: self.caps[index],
                        rank: 0,
                        saturated: true,
                    };
                } else {
                    cell.whole += 1;
                    cell.rank = 0;
                }
            }
        }
        next.renumber();
        next
    }

    /// Reindex live dimensions through a simultaneous qualified source update.
    /// A reset overrides its old-coordinate selection. Source authentication
    /// and the COMMIT role remain obligations of the caller.
    #[implements("FR-922-AC-14", "FSpec-FR-725-AC-16")]
    pub(super) fn post_image(
        &self,
        corner: &[u64],
        caps: &[u64],
        sources: &[Option<usize>],
        resets: &[Option<u64>],
    ) -> Option<(Self, Vec<u64>)> {
        if caps.len() != sources.len()
            || caps.len() != resets.len()
            || !self
                .closure_vertices()
                .iter()
                .any(|candidate| candidate == corner)
        {
            return None;
        }
        let mut cells = Vec::with_capacity(caps.len());
        let mut image = Vec::with_capacity(caps.len());
        for ((cap, source), reset) in caps.iter().zip(sources).zip(resets) {
            let maximum = cap.checked_sub(1)?;
            let (cell, vertex) = if let Some(value) = reset {
                if value > &maximum {
                    (
                        Cell {
                            whole: *cap,
                            rank: 0,
                            saturated: true,
                        },
                        maximum,
                    )
                } else {
                    (
                        Cell {
                            whole: *value,
                            rank: 0,
                            saturated: false,
                        },
                        *value,
                    )
                }
            } else {
                let source = source.as_ref().copied()?;
                let cell = self.cells.get(source)?;
                let source_cap = *self.caps.get(source)?;
                let vertex = *corner.get(source)?;
                // An old saturated age is known only to exceed its own M.
                // A larger target cap would recover information already lost.
                if cell.saturated && source_cap < *cap {
                    return None;
                }
                if cell.saturated || cell.whole > maximum || cell.rank > 0 && cell.whole == maximum
                {
                    (
                        Cell {
                            whole: *cap,
                            rank: 0,
                            saturated: true,
                        },
                        maximum,
                    )
                } else {
                    (*cell, vertex)
                }
            };
            cells.push(cell);
            image.push(vertex);
        }
        let mut target = Self {
            caps: caps.to_vec(),
            cells,
        };
        target.renumber();
        target
            .closure_vertices()
            .iter()
            .any(|candidate| candidate == &image)
            .then_some((target, image))
    }

    /// The region after the clock is set to the integer `value`.
    pub(super) fn reset(&self, clock: usize, value: u64) -> Self {
        let mut next = self.clone();
        next.cells[clock] = if value >= self.caps[clock] {
            Cell {
                whole: self.caps[clock],
                rank: 0,
                saturated: true,
            }
        } else {
            Cell {
                whole: value,
                rank: 0,
                saturated: false,
            }
        };
        next.renumber();
        next
    }

    /// Close the gaps left in the rank order.
    #[implements("FR-920-AC-2", "FR-877-AC-10")]
    fn renumber(&mut self) {
        let mut ranks: Vec<u32> = Vec::with_capacity(self.cells.len());
        ranks.extend(
            self.cells
                .iter()
                .filter(|cell| !cell.saturated && cell.rank > 0)
                .map(|cell| cell.rank),
        );
        ranks.sort_unstable();
        ranks.dedup();
        for cell in &mut self.cells {
            if cell.rank > 0 {
                let position = ranks.binary_search(&cell.rank).unwrap_or(0);
                cell.rank = u32::try_from(position + 1).unwrap_or(u32::MAX);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-204-AC-9", "FR-202-AC-8")]
    fn a_race_class_replays_from_the_actual_fraction_and_projects_away_its_timer() {
        let third = Rational::new(1_u64.into(), 3_u64.into()).expect("one third");
        let before = vec![third, Rational::from_integer(0_u64.into())];
        let start = CheckerRegion::from_valuation(&before[..1], &[3], 1)
            .and_then(|region| region.with_race_clock(2))
            .expect("a fresh race clock");
        let open = start.successor();
        assert_eq!(
            open.delay_from(&before, 1),
            Some(Rational::new(1_u64.into(), 3_u64.into()).expect("one third"))
        );
        let boundary = open.successor();
        assert_eq!(
            boundary.delay_from(&before, 1),
            Some(Rational::new(2_u64.into(), 3_u64.into()).expect("two thirds"))
        );
        assert_eq!(
            boundary
                .without_race_clock()
                .expect("model projection")
                .places(),
            vec![ClockPlace::Integer(1)]
        );
        assert_eq!(
            start.places(),
            vec![
                ClockPlace::Open {
                    integer: 0,
                    class: 1
                },
                ClockPlace::Integer(0)
            ]
        );
    }

    #[test]
    #[trace("FR-204-AC-11")]
    fn an_unbounded_race_class_is_open_and_never_recovers_a_saturated_fraction() {
        let start = CheckerRegion::from_places(&[1], &[ClockPlace::Saturated])
            .and_then(|region| region.with_race_clock(1))
            .expect("one saturated model clock");
        let future = start.successor();
        assert!(!future.instant());
        assert_eq!(future.successor(), future);
        assert_eq!(
            future
                .without_race_clock()
                .expect("model projection")
                .packed(3),
            Some(vec![3])
        );
        assert_eq!(
            future.delay_from(
                &[
                    Rational::from_integer(2_u64.into()),
                    Rational::from_integer(0_u64.into())
                ],
                1
            ),
            Some(Rational::from_integer(1_u64.into()))
        );
    }
    use serde_json::Value;

    fn parse(text: &str) -> ClockPlace {
        if text == "s" {
            return ClockPlace::Saturated;
        }
        if let Some(rest) = text.strip_prefix('i') {
            return ClockPlace::Integer(rest.parse().expect("an integer"));
        }
        let rest = text.strip_prefix('o').expect("a place");
        let (integer, class) = rest.split_once('.').expect("o<integer>.<class>");
        ClockPlace::Open {
            integer: integer.parse().expect("an integer"),
            class: class.parse().expect("a class"),
        }
    }

    fn places(value: &Value) -> Vec<ClockPlace> {
        value
            .as_array()
            .expect("places")
            .iter()
            .map(|place| parse(place.as_str().expect("a place")))
            .collect()
    }

    /// Run every fixture case against `successor`; the first mismatch is the
    /// error. `None` when the fixture is not on disk (a packaged crate).
    fn run_fixture(
        successor: impl Fn(&CheckerRegion) -> CheckerRegion,
    ) -> Option<Result<(), String>> {
        let path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../testdata/timed/region_paths.json"
        );
        let text = std::fs::read_to_string(path).ok()?;
        let fixture: Value = serde_json::from_str(&text).expect("the fixture is JSON");
        for case in fixture["cases"].as_array().expect("cases") {
            let name = case["name"].as_str().expect("a name");
            let caps: Vec<u64> = case["caps"]
                .as_array()
                .expect("caps")
                .iter()
                .map(|cap| cap.as_u64().expect("a cap"))
                .collect();
            let mut region: Option<CheckerRegion> = None;
            for step in case["steps"].as_array().expect("steps") {
                let next = match step["op"].as_str().expect("an op") {
                    "start" => match CheckerRegion::from_places(&caps, &places(&step["places"])) {
                        Some(start) => start,
                        None => return Some(Err(format!("{name}: the start places are invalid"))),
                    },
                    "succ" => successor(region.as_ref().expect("a start")),
                    "reset" => region.as_ref().expect("a start").reset(
                        usize::try_from(step["clock"].as_u64().expect("a clock")).expect("fits"),
                        step["value"].as_u64().expect("a value"),
                    ),
                    other => return Some(Err(format!("{name}: unknown op {other}"))),
                };
                if let Some(expect) = step.get("expect") {
                    if next.places() != places(expect) {
                        return Some(Err(format!(
                            "{name}: expected {expect}, got {:?}",
                            next.places()
                        )));
                    }
                }
                region = Some(next);
            }
        }
        Some(Ok(()))
    }

    #[trace("FR-922-AC-1")]
    #[test]
    fn the_checker_successor_follows_the_hand_paths() {
        if let Some(outcome) = run_fixture(CheckerRegion::successor) {
            outcome.expect("every hand path is followed");
        }
    }

    #[trace("FR-922-AC-5")]
    #[test]
    fn checker_closure_vertices_follow_its_fraction_ranks() {
        let region = CheckerRegion::from_places(
            &[3, 3, 3, 3],
            &[
                ClockPlace::Integer(0),
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
                ClockPlace::Open {
                    integer: 1,
                    class: 2,
                },
                ClockPlace::Saturated,
            ],
        )
        .expect("ordered open ranks form a region");

        assert_eq!(
            region.closure_vertices(),
            vec![vec![0, 1, 2, 2], vec![0, 0, 2, 2], vec![0, 0, 1, 2]],
            "the independent checker produces the same mathematical closure",
        );
    }

    #[trace("FR-922-AC-13")]
    #[test]
    fn general_wait_primitives_keep_the_actual_region_and_positive_plateaus() {
        let open = CheckerRegion::from_places(
            &[2, 2],
            &[
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
                ClockPlace::Open {
                    integer: 0,
                    class: 2,
                },
            ],
        )
        .expect("two ordered live fractions");
        assert_eq!(open.unit_corner(&[0, 0]), Some(vec![1, 1]));
        assert_eq!(open.unit_corner(&[0, 1]), None);
        assert_eq!(open.unit_corner(&[1]), None);
        assert_eq!(open.unit_corner(&[u64::MAX, u64::MAX]), None);
        let boundary = open
            .successor_at_corner(&[1, 1])
            .expect("top fraction hits first");
        assert_eq!(
            boundary.places(),
            vec![
                ClockPlace::Open {
                    integer: 0,
                    class: 1
                },
                ClockPlace::Integer(1)
            ]
        );
        assert_eq!(open.successor_at_corner(&[0, 0]), None);
        let mixed = CheckerRegion::from_places(
            &[3, 2],
            &[
                ClockPlace::Saturated,
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
            ],
        )
        .expect("mixed live region");
        assert_eq!(mixed.unit_corner(&[2, 0]), Some(vec![2, 1]));
        assert_eq!(mixed.unit_corner(&[2, 1]), None);
        let saturated =
            CheckerRegion::from_places(&[3], &[ClockPlace::Saturated]).expect("saturated");
        assert_eq!(saturated.unit_corner(&[2]), Some(vec![2]));
        let empty = CheckerRegion::from_places(&[], &[]).expect("no live clocks");
        assert_eq!(empty.unit_corner(&[]), Some(vec![]));
    }

    /// A successor that jumps every clock to its next integer skips the
    /// regions between two integer crossings: the fixture catches it.
    #[trace("FR-922-AC-1")]
    #[test]
    fn a_successor_that_skips_the_region_between_two_integer_crossings_is_caught() {
        let skipping = |region: &CheckerRegion| region.successor().successor();
        if let Some(outcome) = run_fixture(skipping) {
            assert!(
                outcome.is_err(),
                "the fixture must reject a skipping successor"
            );
        }
    }

    #[trace("FR-922-AC-1")]
    #[test]
    fn an_all_saturated_region_is_unbounded_and_its_own_successor() {
        let region =
            CheckerRegion::from_places(&[2, 3], &[ClockPlace::Saturated, ClockPlace::Saturated])
                .expect("valid places");
        assert!(region.is_unbounded());
        assert_eq!(region.successor(), region);
    }

    #[trace("FR-922-AC-1")]
    #[test]
    fn a_clock_leaving_its_largest_comparison_saturates_immediately() {
        let at_cap_minus_one = CheckerRegion::from_places(&[2], &[ClockPlace::Integer(1)])
            .expect("an integer below the cap is a region");
        let saturated = at_cap_minus_one.successor();
        assert_eq!(saturated.places(), vec![ClockPlace::Saturated]);
        assert_eq!(saturated.successor(), saturated);
    }

    #[trace("FR-920-AC-1")]
    #[test]
    fn places_with_a_rank_gap_or_above_the_cap_are_refused() {
        let open = |integer, class| ClockPlace::Open { integer, class };
        assert!(CheckerRegion::from_places(&[3], &[open(0, 2)]).is_none());
        assert!(CheckerRegion::from_places(&[3], &[open(2, 1)]).is_none());
        assert!(CheckerRegion::from_places(&[3], &[ClockPlace::Integer(3)]).is_none());
    }

    #[trace("FR-877-AC-10")]
    #[test]
    fn saturated_departure_compacts_the_remaining_joint_fraction_order() {
        let region = CheckerRegion::from_places(
            &[2, 4, 5],
            &[
                ClockPlace::Integer(1),
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
                ClockPlace::Open {
                    integer: 2,
                    class: 2,
                },
            ],
        )
        .expect("joint model and elapsed places");
        let successor = region.successor();
        assert_eq!(
            successor.places(),
            vec![
                ClockPlace::Saturated,
                ClockPlace::Open {
                    integer: 0,
                    class: 1
                },
                ClockPlace::Open {
                    integer: 2,
                    class: 2
                },
            ]
        );
        assert!(CheckerRegion::from_places(&[2, 4, 5], &successor.places()).is_some());
    }

    #[trace("FR-922-AC-14", "FSpec-FR-725-AC-16")]
    #[test]
    fn general_live_post_image_reads_old_carries_then_overrides_resets_and_compacts_ranks() {
        let source = CheckerRegion::from_places(
            &[5, 7, 4],
            &[
                ClockPlace::Open {
                    integer: 1,
                    class: 1,
                },
                ClockPlace::Open {
                    integer: 2,
                    class: 2,
                },
                ClockPlace::Saturated,
            ],
        )
        .unwrap();
        let (target, corner) = source
            .post_image(
                &[2, 3, 3],
                &[7, 5, 3, 9],
                &[Some(1), Some(0), Some(2), None],
                &[None, Some(4), None, Some(6)],
            )
            .unwrap();
        assert_eq!(
            target.places(),
            vec![
                ClockPlace::Open {
                    integer: 2,
                    class: 1
                },
                ClockPlace::Integer(4),
                ClockPlace::Saturated,
                ClockPlace::Integer(6),
            ]
        );
        assert_eq!(corner, vec![3, 4, 2, 6]);
        let swapped = CheckerRegion::from_places(
            &[5, 7],
            &[
                ClockPlace::Open {
                    integer: 1,
                    class: 1,
                },
                ClockPlace::Open {
                    integer: 3,
                    class: 2,
                },
            ],
        )
        .unwrap();
        let (target, corner) = swapped
            .post_image(&[2, 4], &[7, 5], &[Some(1), Some(0)], &[None, None])
            .unwrap();
        assert_eq!(
            target.places(),
            vec![
                ClockPlace::Open {
                    integer: 3,
                    class: 2
                },
                ClockPlace::Open {
                    integer: 1,
                    class: 1
                }
            ]
        );
        assert_eq!(corner, vec![4, 2]);
    }

    #[trace("FR-922-AC-14", "FSpec-FR-725-AC-16")]
    #[test]
    fn general_post_image_never_recovers_a_saturated_age_or_invents_a_new_live_origin() {
        let source = CheckerRegion::from_places(&[3], &[ClockPlace::Saturated]).unwrap();
        assert!(source.post_image(&[2], &[4], &[Some(0)], &[None]).is_none());
        assert!(source.post_image(&[2], &[3], &[None], &[None]).is_none());
        assert!(source.post_image(&[3], &[3], &[Some(0)], &[None]).is_none());
        assert!(source.post_image(&[2], &[3], &[Some(1)], &[None]).is_none());
        let (reset, corner) = source
            .post_image(&[2], &[4], &[Some(0)], &[Some(0)])
            .unwrap();
        assert_eq!(reset.places(), vec![ClockPlace::Integer(0)]);
        assert_eq!(corner, vec![0]);
    }

    #[trace("FR-877-AC-10")]
    #[test]
    fn activation_reset_joins_the_zero_class_without_changing_other_clock_order() {
        let region = CheckerRegion::from_places(
            &[4, 4, 5],
            &[
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
                ClockPlace::Open {
                    integer: 1,
                    class: 3,
                },
                ClockPlace::Open {
                    integer: 2,
                    class: 2,
                },
            ],
        )
        .expect("three joint fraction classes");
        assert_eq!(
            region.reset(2, 0).places(),
            vec![
                ClockPlace::Open {
                    integer: 0,
                    class: 1
                },
                ClockPlace::Open {
                    integer: 1,
                    class: 2
                },
                ClockPlace::Integer(0),
            ]
        );
    }
    #[trace("FR-204-AC-45")]
    #[test]
    fn source_geometry_uses_original_integer_representation_quota() {
        use crate::{ProbabilityDocumentError, ProbabilityKeyAdmission};
        use filament_exact::{Cancel, LimitKind};
        let region = CheckerRegion::from_places(
            &[2],
            &[ClockPlace::Open {
                integer: 0,
                class: 1,
            }],
        )
        .unwrap();
        for bits in [1, 2] {
            for delay in [false, true] {
                let cancel = Cancel::new();
                let mut limits = crate::probability_certificate::document::tests::limits();
                limits.accounting.integer_bits = bits;
                let mut meter = limits.accounting_meter(&cancel);
                let mut storage = 0;
                let mut admission = ProbabilityKeyAdmission::new(
                    &mut meter,
                    &mut storage,
                    limits.storage_bytes,
                    &cancel,
                );
                let result = if delay {
                    region.representative_delay_with_budget(1, &mut admission, &cancel)
                } else {
                    region
                        .representative_with_budget(1, &mut admission, &cancel)
                        .map(|values| values.and_then(|values| values.into_iter().next()))
                };
                if bits == 1 {
                    let error = result
                        .expect_err("the original one-bit integer quota rejects denominator 2");
                    assert!(
                        matches!(admission.refusal(error), ProbabilityDocumentError::Accounting(issue)
                        if issue.limit_kind == LimitKind::IntegerBits && issue.limit == bits && issue.next_charge == Integer::from(2_u64))
                    );
                } else {
                    assert_eq!(
                        result.unwrap(),
                        Some(Rational::new(Integer::one(), Integer::from(2_u64)).unwrap())
                    );
                }
            }
        }
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn source_representative_charges_input_walk_before_output_allocation() {
        use crate::{ProbabilityDocumentError, ProbabilityKeyAdmission};
        use filament_exact::{Cancel, LimitKind};
        let region = CheckerRegion::from_places(&[2], &[ClockPlace::Integer(0)]).unwrap();
        let cancel = Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.accounting.work_units = 0;
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, limits.storage_bytes, &cancel);
        let error = region
            .representative_with_budget(1, &mut admission, &cancel)
            .expect_err("the caller has no work left for the input scan");
        assert!(
            matches!(admission.refusal(error), ProbabilityDocumentError::Accounting(issue)
            if issue.limit_kind == LimitKind::WorkUnits && issue.limit == 0)
        );
        assert_eq!(
            storage, 0,
            "input admission precedes the representative vector reservation"
        );
    }
}
