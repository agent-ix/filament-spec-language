// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned exact enclosure arithmetic for FR-1019's Picard steps.

use crate::model_kernel::{Resources, Stop};
use filament_exact::{Integer, OrderingOperator, Rational};
use fsl_replay::{HybridBox, HybridInterval};
use ix_trace_rs::implements;

/// Enclose each paired coordinate of `bx + [0, h] * rates`.
#[implements("FSpec-FR-652-AC-10")]
pub(crate) fn box_tube(
    bx: &HybridBox,
    h: &Rational,
    rates: &[HybridInterval],
    resources: &Resources<'_>,
) -> Result<HybridBox, Stop> {
    let numbers = resources.numbers();
    let elapsed = HybridInterval {
        lower: Some(numbers.from_integer(&Integer::zero())?),
        upper: Some(numbers.copy(h)?),
    };
    let mut result = Vec::with_capacity(bx.len().min(rates.len()));
    for (value, rate) in bx.iter().zip(rates) {
        resources.poll()?;
        result.push(add(
            value,
            &multiply(&elapsed, rate, resources)?,
            resources,
        )?);
    }
    Ok(result)
}

/// Advance each paired coordinate by the exact interval `h * rates`.
#[implements("FSpec-FR-652-AC-10")]
pub(crate) fn box_advance(
    bx: &HybridBox,
    h: &Rational,
    rates: &[HybridInterval],
    resources: &Resources<'_>,
) -> Result<HybridBox, Stop> {
    let numbers = resources.numbers();
    let elapsed = HybridInterval {
        lower: Some(numbers.copy(h)?),
        upper: Some(numbers.copy(h)?),
    };
    let mut result = Vec::with_capacity(bx.len().min(rates.len()));
    for (value, rate) in bx.iter().zip(rates) {
        resources.poll()?;
        result.push(add(
            value,
            &multiply(&elapsed, rate, resources)?,
            resources,
        )?);
    }
    Ok(result)
}

/// The coordinate-wise hull over the coordinates both boxes carry.
#[implements("FSpec-FR-652-AC-8")]
pub(crate) fn box_hull(
    a: &[HybridInterval],
    b: &[HybridInterval],
    resources: &Resources<'_>,
) -> Result<HybridBox, Stop> {
    let numbers = resources.numbers();
    let mut result = Vec::with_capacity(a.len().min(b.len()));
    for (left, right) in a.iter().zip(b) {
        resources.poll()?;
        result.push(HybridInterval {
            lower: left
                .lower
                .as_ref()
                .zip(right.lower.as_ref())
                .map(|(left, right)| -> Result<Rational, Stop> {
                    if numbers.compare(left, right, OrderingOperator::LessOrEqual)? {
                        Ok(numbers.copy(left)?)
                    } else {
                        Ok(numbers.copy(right)?)
                    }
                })
                .transpose()?,
            upper: left
                .upper
                .as_ref()
                .zip(right.upper.as_ref())
                .map(|(left, right)| -> Result<Rational, Stop> {
                    if numbers.compare(left, right, OrderingOperator::GreaterOrEqual)? {
                        Ok(numbers.copy(left)?)
                    } else {
                        Ok(numbers.copy(right)?)
                    }
                })
                .transpose()?,
        });
    }
    Ok(result)
}

/// Whether every paired coordinate of `a` lies within that coordinate of `b`.
#[implements("FSpec-FR-652-AC-8")]
pub(crate) fn box_within(
    a: &[HybridInterval],
    b: &[HybridInterval],
    resources: &Resources<'_>,
) -> Result<bool, Stop> {
    let numbers = resources.numbers();
    for (value, bound) in a.iter().zip(b) {
        resources.poll()?;
        let lower = match &bound.lower {
            Some(lower) => match value.lower.as_ref() {
                Some(value) => numbers.compare(value, lower, OrderingOperator::GreaterOrEqual)?,
                None => false,
            },
            None => true,
        };
        let upper = match &bound.upper {
            Some(upper) => match value.upper.as_ref() {
                Some(value) => numbers.compare(value, upper, OrderingOperator::LessOrEqual)?,
                None => false,
            },
            None => true,
        };
        if !(lower && upper) {
            return Ok(false);
        }
    }
    Ok(true)
}

#[implements("FSpec-FR-652-AC-10")]
pub(crate) fn add(
    left: &HybridInterval,
    right: &HybridInterval,
    resources: &Resources<'_>,
) -> Result<HybridInterval, Stop> {
    let numbers = resources.numbers();
    Ok(HybridInterval {
        lower: left
            .lower
            .as_ref()
            .zip(right.lower.as_ref())
            .map(|(left, right)| numbers.add(left, right))
            .transpose()?,
        upper: left
            .upper
            .as_ref()
            .zip(right.upper.as_ref())
            .map(|(left, right)| numbers.add(left, right))
            .transpose()?,
    })
}

/// Examine all endpoint products. An absent lower end denotes negative
/// infinity and an absent upper end denotes positive infinity; either times
/// a finite zero contributes exactly zero.
#[implements("FSpec-FR-652-AC-10")]
pub(crate) fn multiply(
    left: &HybridInterval,
    right: &HybridInterval,
    resources: &Resources<'_>,
) -> Result<HybridInterval, Stop> {
    let numbers = resources.numbers();
    let mut minimum: Option<Rational> = None;
    let mut maximum: Option<Rational> = None;
    let mut unbounded_below = false;
    let mut unbounded_above = false;
    for (a, a_negative) in [(&left.lower, true), (&left.upper, false)] {
        resources.poll()?;
        for (b, b_negative) in [(&right.lower, true), (&right.upper, false)] {
            resources.poll()?;
            let finite = match (a, b) {
                (Some(a), Some(b)) => Some(numbers.mul(a, b)?),
                (Some(value), None) | (None, Some(value)) if value.is_zero() => {
                    Some(numbers.from_integer(&Integer::zero())?)
                }
                _ => None,
            };
            if let Some(value) = finite {
                if match minimum.as_ref() {
                    Some(minimum) => numbers.compare(&value, minimum, OrderingOperator::Less)?,
                    None => true,
                } {
                    minimum = Some(numbers.copy(&value)?);
                }
                if match maximum.as_ref() {
                    Some(maximum) => numbers.compare(&value, maximum, OrderingOperator::Greater)?,
                    None => true,
                } {
                    maximum = Some(numbers.copy(&value)?);
                }
            } else {
                let negative_a = a
                    .as_ref()
                    .map_or(a_negative, |value| value.numerator().is_negative());
                let negative_b = b
                    .as_ref()
                    .map_or(b_negative, |value| value.numerator().is_negative());
                if negative_a == negative_b {
                    unbounded_above = true;
                } else {
                    unbounded_below = true;
                }
            }
        }
    }
    Ok(HybridInterval {
        lower: if unbounded_below { None } else { minimum },
        upper: if unbounded_above { None } else { maximum },
    })
}

#[cfg(test)]
mod tests {
    use filament_exact::Cancel;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    use super::*;

    fn number(numerator: i64, denominator: i64) -> Rational {
        fixture_rational(numerator, denominator)
    }

    fn interval(lower: i64, upper: i64) -> HybridInterval {
        HybridInterval {
            lower: Some(number(lower, 1)),
            upper: Some(number(upper, 1)),
        }
    }

    #[trace("FSpec-FR-652-AC-10")]
    #[test]
    fn braking_picard_term_keeps_exact_endpoints_and_zero_rates() {
        let cancel = Cancel::new();
        let resources = Resources::new(&cancel, None);
        let start = vec![interval(0, 20), interval(1, 2)];
        let rates = [interval(-2, -1), interval(0, 0)];
        let elapsed = number(1, 16);
        let tube = box_tube(&start, &elapsed, &rates, &resources).expect("bounded tube");
        assert_eq!(
            tube,
            vec![
                HybridInterval {
                    lower: Some(number(-1, 8)),
                    upper: Some(number(20, 1)),
                },
                interval(1, 2)
            ]
        );
        assert_eq!(
            box_advance(&start, &elapsed, &rates, &resources).expect("bounded advance"),
            vec![
                HybridInterval {
                    lower: Some(number(-1, 8)),
                    upper: Some(number(319, 16)),
                },
                interval(1, 2)
            ]
        );

        let whole = HybridInterval {
            lower: None,
            upper: None,
        };
        assert_eq!(
            multiply(&whole, &interval(0, 0), &resources).expect("zero times whole"),
            interval(0, 0)
        );
        assert_eq!(
            multiply(&interval(0, 0), &whole, &resources).expect("whole times zero"),
            interval(0, 0)
        );
        assert_eq!(
            multiply(
                &HybridInterval {
                    lower: Some(number(0, 1)),
                    upper: None
                },
                &interval(-2, -1),
                &resources
            )
            .expect("unbounded product"),
            HybridInterval {
                lower: None,
                upper: Some(number(0, 1))
            }
        );
        assert_eq!(
            multiply(
                &HybridInterval {
                    lower: None,
                    upper: Some(number(-1, 1))
                },
                &interval(-2, -1),
                &resources
            )
            .expect("unbounded negative product"),
            HybridInterval {
                lower: Some(number(1, 1)),
                upper: None
            }
        );
        assert_eq!(
            multiply(&whole, &interval(-2, 3), &resources).expect("unbounded product"),
            whole
        );

        assert!(box_tube(&Vec::new(), &elapsed, &rates, &resources)
            .expect("empty tube")
            .is_empty());
        assert_eq!(
            box_tube(&start, &elapsed, &rates[..1], &resources)
                .expect("paired tube")
                .len(),
            1
        );
        let partial_start = vec![resources
            .numbers()
            .copy_interval(&start[0])
            .expect("checked interval copy")];
        assert_eq!(
            box_advance(&partial_start, &elapsed, &rates, &resources)
                .expect("paired advance")
                .len(),
            1
        );
    }

    #[trace("FSpec-FR-652-AC-8")]
    #[test]
    fn post_image_hull_preserves_inclusion_and_unbounded_faces() {
        let cancel = Cancel::new();
        let resources = Resources::new(&cancel, None);
        let image = vec![interval(0, 0), interval(1, 2)];
        let narrowed = vec![
            interval(0, 0),
            HybridInterval {
                lower: Some(number(1, 1)),
                upper: Some(number(3, 2)),
            },
        ];
        assert!(!box_within(&image, &narrowed, &resources).expect("containment"));
        assert!(box_within(&narrowed, &image, &resources).expect("containment"));
        assert_eq!(
            box_hull(&narrowed, &image, &resources).expect("hull"),
            image
        );

        let half_line = [HybridInterval {
            lower: None,
            upper: Some(number(2, 1)),
        }];
        assert!(box_within(&[interval(-5, 2)], &half_line, &resources).expect("containment"));
        assert!(!box_within(&half_line, &[interval(-5, 2)], &resources).expect("containment"));
        assert_eq!(
            box_hull(&half_line, &[interval(-5, 3)], &resources).expect("hull"),
            vec![HybridInterval {
                lower: None,
                upper: Some(number(3, 1)),
            }]
        );
        assert!(box_within(&[], &image, &resources).expect("empty containment"));
        assert!(box_within(&image, &[], &resources).expect("empty containment"));
        assert!(box_hull(&image, &[], &resources)
            .expect("empty hull")
            .is_empty());
        assert_eq!(
            box_hull(&image, &narrowed[..1], &resources)
                .expect("short hull")
                .len(),
            1
        );
    }

    #[trace("FR-1019-AC-7")]
    #[test]
    fn advanced_box_uses_the_existing_outward_grid_rounding() {
        let cancel = Cancel::new();
        let resources = Resources::new(&cancel, None);
        let start = vec![interval(0, 0)];
        let rate = HybridInterval {
            lower: Some(number(1, 3)),
            upper: Some(number(1, 3)),
        };
        let exact = box_advance(&start, &number(1, 3), &[rate], &resources).expect("exact advance");
        assert_eq!(
            exact,
            vec![HybridInterval {
                lower: Some(number(1, 9)),
                upper: Some(number(1, 9)),
            }]
        );
        let rounded = crate::arith::box_round(&exact, 8, &resources).expect("rounded advance");
        assert_eq!(
            rounded,
            vec![HybridInterval {
                lower: Some(number(7, 64)),
                upper: Some(number(29, 256)),
            }]
        );
        assert!(box_within(&exact, &rounded, &resources).expect("rounded enclosure"));
        assert_eq!(
            crate::arith::round_interval(&exact[0], 8, &resources).expect("rounded interval"),
            rounded[0]
        );
    }
}
