// SPDX-License-Identifier: AGPL-3.0-or-later
//! Containment of an actual Ready model region in the existing source grid.

use super::*;
use crate::exact_probabilistic::region::Region;
use fsl_eval::simulation::model::ModelSimState;
use fsl_replay::{ClockPlace, DigitalTail, RegionClock, RegionKey};

impl SourceGraph {
    /// Query the whole physical region of an actual Ready position. The
    /// native corner, held predicate, activation and administrative clocks
    /// supply no continuation premise. A missing refinement or fresh source
    /// membership remains unavailable.
    #[allow(
        clippy::too_many_arguments,
        reason = "Borrow the existing model, grid, region and original admission owners."
    )]
    #[implements("FR-204-AC-44", "FR-204-AC-45", "FR-877-AC-12", "FR-877-AC-17")]
    pub(super) fn is_locked_region_admitted(
        &self,
        timed: &TimedSystem<'_, '_>,
        model: &ModelSimState,
        grid: &long_run::Grid,
        region: &Region,
        live: &[usize],
        admission: &mut ProbabilityKeyAdmission<'_>,
    ) -> Result<Option<bool>, ProductRefusal> {
        let Some(source_grid) = &self.source_grid else {
            return Ok(None);
        };
        let count = self.clock_identities.len();
        if self.lattice
            || timed.carries_clocks()
            || timed.places().len() != count
            || live.len() != count
            || !live.iter().copied().eq(0..count)
            || timed.live_clocks(model) != u64::try_from(count).unwrap_or(u64::MAX)
            || timed.places().iter().any(|place| !timed.live(place, model))
            || region.caps() != grid.caps.as_slice()
            || source_grid.scale == 0
            || grid.scale == 0
            || grid.scale % source_grid.scale != 0
        {
            return Ok(None);
        }
        let divisor = grid.scale / source_grid.scale;
        let Some(clocks) = coarsen(region, &source_grid.caps, divisor, admission)? else {
            return Ok(None);
        };
        for (at, expected) in self.clock_identities.iter().enumerate() {
            let actual = admission
                .encode_identity(
                    &LegacyClockIdentity { timed, at },
                    IdentityLimits::default(),
                )
                .map_err(|error| {
                    super::super::source_admission_refusal(admission.refusal(error))
                })?;
            admission
                .work(
                    u64::try_from(actual.len().min(expected.len()))
                        .unwrap_or(u64::MAX)
                        .saturating_add(1),
                )
                .map_err(|_| {
                    super::super::source_admission_refusal(
                        admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied),
                    )
                })?;
            if actual != *expected {
                return Ok(None);
            }
        }
        let cancel = admission.cancel();
        let model_bytes = timed
            .system()
            .state_key_bytes_with_budget(model, IdentityLimits::default(), admission, cancel)
            .map_err(|error| super::super::source_admission_refusal(admission.refusal(error)))?;
        let key = RegionKey {
            binding: None,
            discrete: JsonValue::Null,
            unit: JsonValue::Null,
            scale: source_grid.scale,
            clocks,
            claim_clocks: Vec::new(),
            tail: DigitalTail::Running,
            monitor: None,
            accumulator: None,
            pending: None,
            corner: None,
        }
        .encode_from_canonical_with_budget(
            &model_bytes,
            &self.clock_identities,
            None,
            &timed.source().unit_node,
            IdentityLimits::default(),
            admission,
            cancel,
        )
        .map_err(|error| super::super::source_admission_refusal(admission.refusal(error)))?;
        admission
            .reserve_storage(u64::try_from(key.as_bytes().len()).unwrap_or(u64::MAX))
            .map_err(|_| {
                super::super::source_admission_refusal(
                    admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied),
                )
            })?;
        let key = ProbKey {
            binding: None,
            model: key.as_bytes().to_vec(),
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: Some(key),
        };
        let projected = project_admitted(&key, admission)?;
        admission
            .work(
                u64::try_from(self.keys.len())
                    .unwrap_or(u64::MAX)
                    .saturating_mul(
                        u64::try_from(projected.len())
                            .unwrap_or(u64::MAX)
                            .saturating_add(1),
                    ),
            )
            .map_err(|_| {
                super::super::source_admission_refusal(
                    admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied),
                )
            })?;
        let fresh = self
            .keys
            .iter()
            .zip(&self.fresh)
            .any(|(key, fresh)| *fresh && *key == projected);
        Ok(fresh.then(|| !self.divergent.contains(&projected)))
    }
}

/// Write x_G = n + f and divide by the integral scale ratio d. Its source
/// integer is n/d; its nonzero fraction is ordered by (n%d,f), with f=0 for
/// an Integer place. No region valuation is selected. Old saturation is
/// accepted only when its whole interval is beyond the source's last constant.
#[implements("FR-204-AC-44", "FR-204-AC-45")]
fn coarsen(
    region: &Region,
    caps: &[u64],
    divisor: u64,
    admission: &mut ProbabilityKeyAdmission<'_>,
) -> Result<Option<Vec<RegionClock>>, ProductRefusal> {
    if divisor == 0 || region.caps().len() != caps.len() {
        return Ok(None);
    }
    admission
        .work(
            u64::try_from(caps.len())
                .unwrap_or(u64::MAX)
                .saturating_add(1),
        )
        .map_err(|_| {
            super::super::source_admission_refusal(
                admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied),
            )
        })?;
    for (old, cap) in region.caps().iter().zip(caps) {
        let Some(last) = cap
            .checked_sub(1)
            .and_then(|last| last.checked_mul(divisor))
        else {
            return Ok(None);
        };
        if old.checked_sub(1).is_none_or(|old_last| old_last < last) {
            return Ok(None);
        }
    }
    let count = caps.len();
    let width = std::mem::size_of::<ClockPlace>()
        + std::mem::size_of::<RegionClock>()
        + std::mem::size_of::<Option<(u64, u32)>>()
        + std::mem::size_of::<(u64, u32)>();
    admission
        .reserve_storage(u64::try_from(count.saturating_mul(width)).unwrap_or(u64::MAX))
        .map_err(|_| {
            super::super::source_admission_refusal(
                admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied),
            )
        })?;
    let work = u64::try_from(count).unwrap_or(u64::MAX).saturating_add(1);
    admission.work(work.saturating_mul(work)).map_err(|_| {
        super::super::source_admission_refusal(
            admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied),
        )
    })?;
    let old = region.places();
    let mut fractions = Vec::with_capacity(count);
    let mut order = Vec::with_capacity(count);
    let mut clocks = Vec::with_capacity(count);
    for (place, cap) in old.into_iter().zip(caps) {
        let last = (cap - 1) * divisor;
        let (place, fraction) = match place {
            ClockPlace::Integer(n) if n <= last => {
                let remainder = n % divisor;
                if remainder == 0 {
                    (ClockPlace::Integer(n / divisor), None)
                } else {
                    (
                        ClockPlace::Open {
                            integer: n / divisor,
                            class: 1,
                        },
                        Some((remainder, 0)),
                    )
                }
            }
            ClockPlace::Open { integer: n, class } if n < last => (
                ClockPlace::Open {
                    integer: n / divisor,
                    class: 1,
                },
                Some((n % divisor, class)),
            ),
            ClockPlace::Integer(_) | ClockPlace::Open { .. } | ClockPlace::Saturated => {
                (ClockPlace::Saturated, None)
            }
        };
        fractions.push(fraction);
        if let Some(fraction) = fraction {
            order.push(fraction);
        }
        clocks.push(RegionClock {
            identity: JsonValue::Null,
            cap: *cap,
            place,
        });
    }
    order.sort_unstable();
    order.dedup();
    for (clock, fraction) in clocks.iter_mut().zip(fractions) {
        if let Some(fraction) = fraction {
            let at = order
                .binary_search(&fraction)
                .map_err(|_| fault("source-fraction-rank-exists"))?;
            let class = u32::try_from(at.saturating_add(1))
                .map_err(|_| fault("source-fraction-rank-fits"))?;
            let ClockPlace::Open { class: actual, .. } = &mut clock.place else {
                return Err(fault("source-open-fraction"));
            };
            *actual = class;
        }
    }
    Ok(Some(clocks))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-204-AC-44", "FR-204-AC-45")]
    #[test]
    fn source_region_coarsening_orders_residues_before_native_fraction_classes() {
        let region = Region::of(
            &[7; 5],
            &[
                ClockPlace::Integer(1),
                ClockPlace::Open {
                    integer: 1,
                    class: 1,
                },
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
                ClockPlace::Integer(2),
                ClockPlace::Saturated,
            ],
        )
        .unwrap();
        let cancel = Cancel::new();
        let mut meter = filament_exact::Meter::new(fsl_replay::AccountingLimits::default().0);
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, u64::MAX, &cancel);
        let clocks = coarsen(&region, &[4; 5], 2, &mut admission)
            .unwrap()
            .unwrap();
        assert_eq!(
            clocks.iter().map(|clock| clock.place).collect::<Vec<_>>(),
            vec![
                ClockPlace::Open {
                    integer: 0,
                    class: 2
                },
                ClockPlace::Open {
                    integer: 0,
                    class: 3
                },
                ClockPlace::Open {
                    integer: 0,
                    class: 1
                },
                ClockPlace::Integer(1),
                ClockPlace::Saturated,
            ]
        );
    }

    #[trace("FR-204-AC-44", "FR-204-AC-45")]
    #[test]
    fn source_region_coarsening_refuses_an_old_saturated_interval_crossing_source_boundaries() {
        let region = Region::of(&[5], &[ClockPlace::Saturated]).unwrap();
        let cancel = Cancel::new();
        let mut meter = filament_exact::Meter::new(fsl_replay::AccountingLimits::default().0);
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, u64::MAX, &cancel);
        assert!(
            coarsen(&region, &[4], 2, &mut admission).unwrap().is_none(),
            "native x>4 spans source x/2<3 and x/2>3, so it has no single source place"
        );
        assert_eq!(
            storage, 0,
            "an unproved containment allocates no mapped geometry"
        );
    }
}
