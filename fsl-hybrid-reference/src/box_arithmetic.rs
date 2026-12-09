// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned exact enclosure arithmetic for FR-1019's Picard steps.

use filament_exact::{Integer, Rational};
use fsl_replay::{HybridBox, HybridInterval};
use ix_trace_rs::implements;

/// Enclose each paired coordinate of `bx + [0, h] * rates`.
#[implements("FSpec-FR-652-AC-10")]
pub(crate) fn box_tube(bx: &HybridBox, h: &Rational, rates: &[HybridInterval]) -> HybridBox {
    let elapsed = HybridInterval {
        lower: Some(Rational::from_integer(Integer::zero())),
        upper: Some(h.clone()),
    };
    bx.iter()
        .zip(rates)
        .map(|(value, rate)| add(value, &multiply(&elapsed, rate)))
        .collect()
}

/// Advance each paired coordinate by the exact interval `h * rates`.
#[implements("FSpec-FR-652-AC-10")]
pub(crate) fn box_advance(bx: &HybridBox, h: &Rational, rates: &[HybridInterval]) -> HybridBox {
    let elapsed = HybridInterval {
        lower: Some(h.clone()),
        upper: Some(h.clone()),
    };
    bx.iter()
        .zip(rates)
        .map(|(value, rate)| add(value, &multiply(&elapsed, rate)))
        .collect()
}

/// The coordinate-wise hull over the coordinates both boxes carry.
#[implements("FSpec-FR-652-AC-8")]
pub(crate) fn box_hull(a: &[HybridInterval], b: &[HybridInterval]) -> HybridBox {
    a.iter()
        .zip(b)
        .map(|(left, right)| HybridInterval {
            lower: left
                .lower
                .as_ref()
                .zip(right.lower.as_ref())
                .map(|(left, right)| left.min(right).clone()),
            upper: left
                .upper
                .as_ref()
                .zip(right.upper.as_ref())
                .map(|(left, right)| left.max(right).clone()),
        })
        .collect()
}

/// Whether every paired coordinate of `a` lies within that coordinate of `b`.
#[implements("FSpec-FR-652-AC-8")]
pub(crate) fn box_within(a: &[HybridInterval], b: &[HybridInterval]) -> bool {
    a.iter().zip(b).all(|(value, bound)| {
        let lower = match &bound.lower {
            Some(lower) => value.lower.as_ref().is_some_and(|value| value >= lower),
            None => true,
        };
        let upper = match &bound.upper {
            Some(upper) => value.upper.as_ref().is_some_and(|value| value <= upper),
            None => true,
        };
        lower && upper
    })
}

#[implements("FSpec-FR-652-AC-10")]
pub(crate) fn add(left: &HybridInterval, right: &HybridInterval) -> HybridInterval {
    HybridInterval {
        lower: left
            .lower
            .as_ref()
            .zip(right.lower.as_ref())
            .map(|(left, right)| left.add(right)),
        upper: left
            .upper
            .as_ref()
            .zip(right.upper.as_ref())
            .map(|(left, right)| left.add(right)),
    }
}

/// Examine all endpoint products. An absent lower end denotes negative
/// infinity and an absent upper end denotes positive infinity; either times
/// a finite zero contributes exactly zero.
#[implements("FSpec-FR-652-AC-10")]
pub(crate) fn multiply(left: &HybridInterval, right: &HybridInterval) -> HybridInterval {
    let mut minimum: Option<Rational> = None;
    let mut maximum: Option<Rational> = None;
    let mut unbounded_below = false;
    let mut unbounded_above = false;
    for (a, a_negative) in [(&left.lower, true), (&left.upper, false)] {
        for (b, b_negative) in [(&right.lower, true), (&right.upper, false)] {
            let finite = match (a, b) {
                (Some(a), Some(b)) => Some(a.mul(b)),
                (Some(value), None) | (None, Some(value)) if value.is_zero() => {
                    Some(Rational::from_integer(Integer::zero()))
                }
                _ => None,
            };
            if let Some(value) = finite {
                if minimum.as_ref().is_none_or(|minimum| &value < minimum) {
                    minimum = Some(value.clone());
                }
                if maximum.as_ref().is_none_or(|maximum| &value > maximum) {
                    maximum = Some(value);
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
    HybridInterval {
        lower: if unbounded_below { None } else { minimum },
        upper: if unbounded_above { None } else { maximum },
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    fn number(numerator: i64, denominator: i64) -> Rational {
        Rational::new(Integer::from(numerator), Integer::from(denominator))
            .expect("nonzero literal denominator")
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
        let start = vec![interval(0, 20), interval(1, 2)];
        let rates = [interval(-2, -1), interval(0, 0)];
        let elapsed = number(1, 16);
        let tube = box_tube(&start, &elapsed, &rates);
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
            box_advance(&start, &elapsed, &rates),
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
        assert_eq!(multiply(&whole, &interval(0, 0)), interval(0, 0));
        assert_eq!(multiply(&interval(0, 0), &whole), interval(0, 0));
        assert_eq!(
            multiply(
                &HybridInterval {
                    lower: Some(number(0, 1)),
                    upper: None
                },
                &interval(-2, -1)
            ),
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
                &interval(-2, -1)
            ),
            HybridInterval {
                lower: Some(number(1, 1)),
                upper: None
            }
        );
        assert_eq!(multiply(&whole, &interval(-2, 3)), whole);

        assert!(box_tube(&Vec::new(), &elapsed, &rates).is_empty());
        assert_eq!(box_tube(&start, &elapsed, &rates[..1]).len(), 1);
        assert_eq!(box_advance(&start[..1].to_vec(), &elapsed, &rates).len(), 1);
    }

    #[trace("FSpec-FR-652-AC-8")]
    #[test]
    fn post_image_hull_preserves_inclusion_and_unbounded_faces() {
        let image = vec![interval(0, 0), interval(1, 2)];
        let narrowed = vec![
            interval(0, 0),
            HybridInterval {
                lower: Some(number(1, 1)),
                upper: Some(number(3, 2)),
            },
        ];
        assert!(!box_within(&image, &narrowed));
        assert!(box_within(&narrowed, &image));
        assert_eq!(box_hull(&narrowed, &image), image);

        let half_line = [HybridInterval {
            lower: None,
            upper: Some(number(2, 1)),
        }];
        assert!(box_within(&[interval(-5, 2)], &half_line));
        assert!(!box_within(&half_line, &[interval(-5, 2)]));
        assert_eq!(
            box_hull(&half_line, &[interval(-5, 3)]),
            vec![HybridInterval {
                lower: None,
                upper: Some(number(3, 1)),
            }]
        );
        assert!(box_within(&[], &image));
        assert!(box_within(&image, &[]));
        assert!(box_hull(&image, &[]).is_empty());
        assert_eq!(box_hull(&image, &narrowed[..1]).len(), 1);
    }

    #[trace("FR-1019-AC-7")]
    #[test]
    fn advanced_box_uses_the_existing_outward_grid_rounding() {
        let start = vec![interval(0, 0)];
        let rate = HybridInterval {
            lower: Some(number(1, 3)),
            upper: Some(number(1, 3)),
        };
        let exact = box_advance(&start, &number(1, 3), &[rate]);
        assert_eq!(
            exact,
            vec![HybridInterval {
                lower: Some(number(1, 9)),
                upper: Some(number(1, 9)),
            }]
        );
        let rounded = crate::arith::box_round(&exact, 8);
        assert_eq!(
            rounded,
            vec![HybridInterval {
                lower: Some(number(7, 64)),
                upper: Some(number(29, 256)),
            }]
        );
        assert!(box_within(&exact, &rounded));
        assert_eq!(crate::arith::round_interval(&exact[0], 8), rounded[0]);
    }
}
