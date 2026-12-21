// SPDX-License-Identifier: AGPL-3.0-or-later
//! Three-valued truth signals over a behaviour's positions and the
//! pointwise meaning of a claim's operators over them (FSpec FR-193
//! "Behaviours and positions", FR-416 "Pointwise meaning").
//!
//! A timeline is a sequence of segments, each a stretch of positions with
//! clock values `[low, high]` (`[low, high)` for a cut segment), ordered by
//! segment and then by clock, followed by an unknown tail: every position
//! past the last known one, with clock values from `tail` on. A signal gives
//! each segment a partition into instants and open stretches, each with one
//! truth value; every tail position is unknown.

use fsl_replay_base::hybrid_replay::real::ExactRealExt as _;
use std::cmp::Ordering;

use filament_exact::Rational;

use super::interval::Tri;
use super::real::ExactReal;
use super::{HybridCheck, HybridReplayRefusal};

/// The clock span of one segment.
#[derive(Debug)]
pub(crate) struct Span {
    pub(crate) low: ExactReal,
    pub(crate) high: ExactReal,
    pub(crate) high_closed: bool,
}

/// One stretch of a segment's partition: the instant `low` when `point`,
/// else the open interval `(low, high)`.
#[derive(Debug)]
pub(crate) struct Piece {
    pub(crate) low: ExactReal,
    pub(crate) high: ExactReal,
    pub(crate) point: bool,
    pub(crate) value: Tri,
}

/// A truth value per position of a timeline's known segments.
pub(crate) type Signal = Vec<Vec<Piece>>;

/// An operator's interval over clock offsets.
#[derive(Debug)]
pub(crate) struct Window {
    pub(crate) lower: Rational,
    pub(crate) lower_open: bool,
    pub(crate) upper: Option<Rational>,
    pub(crate) upper_open: bool,
}

/// One end of a stretch of clock values.
#[derive(Debug)]
struct End {
    at: ExactReal,
    open: bool,
}

type Checked<T> = Result<T, HybridReplayRefusal>;

impl Span {
    /// A copy under the check's bounds and storage.
    pub(crate) fn copy(&self, meter: &HybridCheck<'_>) -> Checked<Self> {
        Ok(Self {
            low: self.low.copy(meter)?,
            high: self.high.copy(meter)?,
            high_closed: self.high_closed,
        })
    }
}

impl Piece {
    /// A copy under the check's bounds and storage.
    pub(crate) fn copy(&self, meter: &HybridCheck<'_>) -> Checked<Self> {
        Ok(Self {
            low: self.low.copy(meter)?,
            high: self.high.copy(meter)?,
            point: self.point,
            value: self.value,
        })
    }
}

impl Window {
    /// A copy under the check's bounds and storage.
    pub(crate) fn copy(&self, meter: &HybridCheck<'_>) -> Checked<Self> {
        Ok(Self {
            lower: meter.copy(&self.lower)?,
            lower_open: self.lower_open,
            upper: self.upper.as_ref().map(|q| meter.copy(q)).transpose()?,
            upper_open: self.upper_open,
        })
    }
}

impl End {
    fn copy(&self, meter: &HybridCheck<'_>) -> Checked<Self> {
        Ok(Self {
            at: self.at.copy(meter)?,
            open: self.open,
        })
    }
}

/// Whether the clock values between `lower` and `upper` (`None`: no end)
/// are a nonempty set.
fn nonempty(lower: Option<&End>, upper: Option<&End>, meter: &HybridCheck<'_>) -> Checked<bool> {
    Ok(match (lower, upper) {
        (None, _) | (_, None) => true,
        (Some(lower), Some(upper)) => match lower.at.compare(&upper.at, meter)? {
            Ordering::Less => true,
            Ordering::Equal => !lower.open && !upper.open,
            Ordering::Greater => false,
        },
    })
}

/// The greater of two lower ends, `None` being no end; at a tie, open when
/// either is.
fn max_lower(a: Option<End>, b: Option<End>, meter: &HybridCheck<'_>) -> Checked<Option<End>> {
    Ok(match (a, b) {
        (None, other) | (other, None) => other,
        (Some(a), Some(b)) => Some(match a.at.compare(&b.at, meter)? {
            Ordering::Greater => a,
            Ordering::Less => b,
            Ordering::Equal => End {
                open: a.open || b.open,
                at: a.at,
            },
        }),
    })
}

/// The lesser of two upper ends, `None` being no end.
fn min_upper(a: Option<End>, b: Option<End>, meter: &HybridCheck<'_>) -> Checked<Option<End>> {
    Ok(match (a, b) {
        (None, other) | (other, None) => other,
        (Some(a), Some(b)) => Some(match a.at.compare(&b.at, meter)? {
            Ordering::Less => a,
            Ordering::Greater => b,
            Ordering::Equal => End {
                open: a.open || b.open,
                at: a.at,
            },
        }),
    })
}

/// Insert `point` into the ascending `sorted`, unless an equal one is there.
fn insert_sorted(
    sorted: &mut Vec<ExactReal>,
    point: ExactReal,
    meter: &HybridCheck<'_>,
) -> Checked<()> {
    let (mut low, mut high) = (0, sorted.len());
    while low < high {
        let middle = low + (high - low) / 2;
        match sorted[middle].compare(&point, meter)? {
            Ordering::Less => low = middle + 1,
            Ordering::Greater => high = middle,
            Ordering::Equal => return Ok(()),
        }
    }
    sorted.insert(low, point);
    Ok(())
}

/// A copy of `points` under the check's bounds and storage.
fn copy_points(points: &[ExactReal], meter: &HybridCheck<'_>) -> Checked<Vec<ExactReal>> {
    let mut copied = Vec::new();
    meter.growth(&mut copied, points.len())?;
    for point in points {
        copied.push(point.copy(meter)?);
    }
    Ok(copied)
}

/// The pieces of `span` cut at `breakpoints`.
///
/// # Errors
///
/// A stop of the check.
pub(super) fn partition(
    span: &Span,
    breakpoints: Vec<ExactReal>,
    meter: &HybridCheck<'_>,
) -> Checked<Vec<(ExactReal, ExactReal, bool)>> {
    let mut points: Vec<ExactReal> = Vec::new();
    for b in breakpoints {
        let from_low = b.compare(&span.low, meter)? != Ordering::Less;
        let before_high = match b.compare(&span.high, meter)? {
            Ordering::Less => true,
            Ordering::Equal => span.high_closed,
            Ordering::Greater => false,
        };
        if from_low && before_high {
            insert_sorted(&mut points, b, meter)?;
        }
    }
    insert_sorted(&mut points, span.low.copy(meter)?, meter)?;
    if span.high_closed {
        insert_sorted(&mut points, span.high.copy(meter)?, meter)?;
    }
    let mut pieces = Vec::with_capacity(points.len() * 2);
    for (i, point) in points.iter().enumerate() {
        pieces.push((point.copy(meter)?, point.copy(meter)?, true));
        let next = match points.get(i + 1) {
            Some(next) => Some(next.copy(meter)?),
            None if !span.high_closed && point.compare(&span.high, meter)? == Ordering::Less => {
                Some(span.high.copy(meter)?)
            }
            None => None,
        };
        if let Some(next) = next {
            pieces.push((point.copy(meter)?, next, false));
        }
    }
    Ok(pieces)
}

/// The value of `pieces` at the instant `x`.
fn value_at(pieces: &[Piece], x: &ExactReal, meter: &HybridCheck<'_>) -> Checked<Tri> {
    for piece in pieces {
        let hit = if piece.point {
            piece.low.compare(x, meter)? == Ordering::Equal
        } else {
            piece.low.compare(x, meter)? == Ordering::Less
                && x.compare(&piece.high, meter)? == Ordering::Less
        };
        if hit {
            return Ok(piece.value);
        }
    }
    Ok(Tri::Unknown)
}

/// A sample instant of the stretch `(low, high, point)`.
fn sample(
    low: &ExactReal,
    high: &ExactReal,
    point: bool,
    meter: &HybridCheck<'_>,
) -> Checked<ExactReal> {
    if point {
        Ok(low.copy(meter)?)
    } else {
        Ok(ExactReal::Rational(low.between(high, meter)?))
    }
}

/// Every breakpoint of `signal`'s segment `k`, the segment's ends included.
fn breakpoints(
    signal: &Signal,
    timeline: &Timeline,
    k: usize,
    meter: &HybridCheck<'_>,
) -> Checked<Vec<ExactReal>> {
    let mut points: Vec<ExactReal> = Vec::new();
    if let Some(pieces) = signal.get(k) {
        for piece in pieces.iter().filter(|p| p.point) {
            points.push(piece.low.copy(meter)?);
        }
    }
    if let Some(span) = timeline.spans.get(k) {
        points.push(span.low.copy(meter)?);
        points.push(span.high.copy(meter)?);
    }
    Ok(points)
}

/// The positions of a behaviour a signal is over.
#[derive(Debug)]
pub(crate) struct Timeline {
    pub(crate) spans: Vec<Span>,
    /// Every position past the known ones has a clock value at or after
    /// this; `None` when the timeline has no unknown tail.
    pub(crate) tail: Option<ExactReal>,
}

/// A position's direction of reading for a window operator.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Direction {
    Future,
    Past,
}

/// One stretch of positions as an operator reads it from a position.
struct Stretch {
    low: ExactReal,
    high: ExactReal,
    point: bool,
    values: [Tri; 2],
}

impl Timeline {
    /// A copy of `signal` under the check's bounds and storage.
    pub(crate) fn copy_signal(signal: &Signal, meter: &HybridCheck<'_>) -> Checked<Signal> {
        Self::map(signal, |value| value, meter)
    }

    /// `f` of two signals, piece by piece.
    ///
    /// # Errors
    ///
    /// A stop of the check.
    pub(crate) fn combine(
        &self,
        a: &Signal,
        b: &Signal,
        f: impl Fn(Tri, Tri) -> Tri,
        meter: &HybridCheck<'_>,
    ) -> Checked<Signal> {
        let mut signal = Vec::with_capacity(self.spans.len());
        for (k, span) in self.spans.iter().enumerate() {
            let empty = Vec::new();
            let (pa, pb) = (a.get(k).unwrap_or(&empty), b.get(k).unwrap_or(&empty));
            let mut points = breakpoints(a, self, k, meter)?;
            points.extend(breakpoints(b, self, k, meter)?);
            let mut pieces = Vec::new();
            for (low, high, point) in partition(span, points, meter)? {
                let at = sample(&low, &high, point, meter)?;
                pieces.push(Piece {
                    value: f(value_at(pa, &at, meter)?, value_at(pb, &at, meter)?),
                    low,
                    high,
                    point,
                });
            }
            signal.push(pieces);
        }
        Ok(signal)
    }

    /// `f` of one signal, piece by piece.
    pub(crate) fn map(
        signal: &Signal,
        f: impl Fn(Tri) -> Tri,
        meter: &HybridCheck<'_>,
    ) -> Checked<Signal> {
        let mut mapped = Vec::new();
        meter.growth(&mut mapped, signal.len())?;
        for pieces in signal {
            let mut segment = Vec::new();
            meter.growth(&mut segment, pieces.len())?;
            for piece in pieces {
                segment.push(Piece {
                    value: f(piece.value),
                    ..piece.copy(meter)?
                });
            }
            mapped.push(segment);
        }
        Ok(mapped)
    }

    /// The pieces of `a` and `b` merged on segment `k`.
    fn merged(
        &self,
        a: &Signal,
        b: &Signal,
        k: usize,
        meter: &HybridCheck<'_>,
    ) -> Checked<Vec<Stretch>> {
        let empty = Vec::new();
        let (pa, pb) = (a.get(k).unwrap_or(&empty), b.get(k).unwrap_or(&empty));
        let Some(span) = self.spans.get(k) else {
            return Ok(Vec::new());
        };
        let mut points = breakpoints(a, self, k, meter)?;
        points.extend(breakpoints(b, self, k, meter)?);
        let mut stretches = Vec::new();
        for (low, high, point) in partition(span, points, meter)? {
            let at = sample(&low, &high, point, meter)?;
            stretches.push(Stretch {
                values: [value_at(pa, &at, meter)?, value_at(pb, &at, meter)?],
                low,
                high,
                point,
            });
        }
        Ok(stretches)
    }

    /// The stretches a `direction` operator at `(k, s)` reads, in reading
    /// order, starting with the position itself, then the tail's start when
    /// reading the future.
    fn reading(
        &self,
        merged: &[Vec<Stretch>],
        k: usize,
        s: &ExactReal,
        direction: Direction,
        meter: &HybridCheck<'_>,
    ) -> Checked<Vec<Stretch>> {
        let mut out = Vec::new();
        let own = merged.get(k).map(Vec::as_slice).unwrap_or(&[]);
        let split = |stretch: &Stretch, out: &mut Vec<Stretch>| -> Checked<()> {
            if stretch.point {
                let order = stretch.low.compare(s, meter)?;
                let keep = match direction {
                    Direction::Future => order != Ordering::Less,
                    Direction::Past => order != Ordering::Greater,
                };
                if keep {
                    out.push(Stretch {
                        low: stretch.low.copy(meter)?,
                        high: stretch.high.copy(meter)?,
                        point: true,
                        values: stretch.values,
                    });
                }
                return Ok(());
            }
            let inside = stretch.low.compare(s, meter)? == Ordering::Less
                && s.compare(&stretch.high, meter)? == Ordering::Less;
            let (from, to) = match direction {
                Direction::Future if inside => (s.copy(meter)?, stretch.high.copy(meter)?),
                Direction::Past if inside => (stretch.low.copy(meter)?, s.copy(meter)?),
                Direction::Future if stretch.low.compare(s, meter)? != Ordering::Less => {
                    (stretch.low.copy(meter)?, stretch.high.copy(meter)?)
                }
                Direction::Past if stretch.high.compare(s, meter)? != Ordering::Greater => {
                    (stretch.low.copy(meter)?, stretch.high.copy(meter)?)
                }
                Direction::Future | Direction::Past => return Ok(()),
            };
            if inside {
                out.push(Stretch {
                    low: s.copy(meter)?,
                    high: s.copy(meter)?,
                    point: true,
                    values: stretch.values,
                });
            }
            out.push(Stretch {
                low: from,
                high: to,
                point: false,
                values: stretch.values,
            });
            Ok(())
        };
        match direction {
            Direction::Future => {
                for stretch in own {
                    split(stretch, &mut out)?;
                }
                for segment in merged.iter().skip(k + 1) {
                    for stretch in segment {
                        out.push(Stretch {
                            low: stretch.low.copy(meter)?,
                            high: stretch.high.copy(meter)?,
                            point: stretch.point,
                            values: stretch.values,
                        });
                    }
                }
            }
            Direction::Past => {
                for stretch in own.iter().rev() {
                    split(stretch, &mut out)?;
                }
                for segment in merged.iter().take(k).rev() {
                    for stretch in segment.iter().rev() {
                        out.push(Stretch {
                            low: stretch.low.copy(meter)?,
                            high: stretch.high.copy(meter)?,
                            point: stretch.point,
                            values: stretch.values,
                        });
                    }
                }
            }
        }
        Ok(out)
    }

    /// The clock values a `direction` operator with `window` reads from
    /// `s`: its lower and upper end.
    fn reach(
        window: &Window,
        s: &ExactReal,
        direction: Direction,
        meter: &HybridCheck<'_>,
    ) -> Checked<(Option<End>, Option<End>)> {
        Ok(match direction {
            Direction::Future => (
                Some(End {
                    at: s.shifted(&window.lower, meter)?,
                    open: window.lower_open,
                }),
                match &window.upper {
                    Some(upper) => Some(End {
                        at: s.shifted(upper, meter)?,
                        open: window.upper_open,
                    }),
                    None => None,
                },
            ),
            Direction::Past => (
                match &window.upper {
                    Some(upper) => Some(End {
                        at: s.shifted(&meter.neg(upper)?, meter)?,
                        open: window.upper_open,
                    }),
                    None => None,
                },
                Some(End {
                    at: s.shifted(&meter.neg(&window.lower)?, meter)?,
                    open: window.lower_open,
                }),
            ),
        })
    }

    /// Whether the stretch meets the clock values `[lower, upper]`.
    fn meets(
        stretch: &Stretch,
        lower: Option<&End>,
        upper: Option<&End>,
        meter: &HybridCheck<'_>,
    ) -> Checked<bool> {
        let own_lower = End {
            at: stretch.low.copy(meter)?,
            open: !stretch.point,
        };
        let own_upper = End {
            at: stretch.high.copy(meter)?,
            open: !stretch.point,
        };
        let lower = lower.map(|end| end.copy(meter)).transpose()?;
        let upper = upper.map(|end| end.copy(meter)).transpose()?;
        let low = max_lower(Some(own_lower), lower, meter)?;
        let high = min_upper(Some(own_upper), upper, meter)?;
        nonempty(low.as_ref(), high.as_ref(), meter)
    }

    /// The candidate breakpoints of an operator's output on segment `k`.
    fn candidates(
        &self,
        signals: &[&Signal],
        window: &Window,
        direction: Direction,
        meter: &HybridCheck<'_>,
    ) -> Checked<Vec<ExactReal>> {
        let mut points = Vec::new();
        for k in 0..self.spans.len() {
            for signal in signals {
                points.extend(breakpoints(signal, self, k, meter)?);
            }
        }
        if let Some(tail) = &self.tail {
            points.push(tail.copy(meter)?);
        }
        let mut shifted = Vec::with_capacity(points.len() * 3);
        for point in &points {
            shifted.push(point.copy(meter)?);
            for offset in std::iter::once(&window.lower).chain(window.upper.as_ref()) {
                let offset = match direction {
                    Direction::Future => meter.neg(offset)?,
                    Direction::Past => meter.copy(offset)?,
                };
                shifted.push(point.shifted(&offset, meter)?);
            }
        }
        Ok(shifted)
    }

    /// The output of a two-operand operator, evaluated at a sample of each
    /// stretch of its candidate partition.
    fn operator(
        &self,
        a: &Signal,
        b: &Signal,
        window: &Window,
        direction: Direction,
        meter: &HybridCheck<'_>,
        at: impl Fn(&[Stretch], Option<&End>, Option<&End>, bool) -> Checked<Tri>,
    ) -> Checked<Signal> {
        let mut merged: Vec<Vec<Stretch>> = Vec::with_capacity(self.spans.len());
        for k in 0..self.spans.len() {
            merged.push(self.merged(a, b, k, meter)?);
        }
        let candidates = self.candidates(&[a, b], window, direction, meter)?;
        let mut signal = Vec::with_capacity(self.spans.len());
        for (k, span) in self.spans.iter().enumerate() {
            let mut pieces = Vec::new();
            for (low, high, point) in partition(span, copy_points(&candidates, meter)?, meter)? {
                let s = sample(&low, &high, point, meter)?;
                let reading = self.reading(&merged, k, &s, direction, meter)?;
                let (lower, upper) = Self::reach(window, &s, direction, meter)?;
                let tail = match (&self.tail, direction) {
                    (Some(tail), Direction::Future) => {
                        let tail = End {
                            at: tail.copy(meter)?,
                            open: false,
                        };
                        nonempty(
                            max_lower(
                                Some(tail),
                                lower.as_ref().map(|end| end.copy(meter)).transpose()?,
                                meter,
                            )?
                            .as_ref(),
                            upper.as_ref(),
                            meter,
                        )?
                    }
                    _ => false,
                };
                pieces.push(Piece {
                    value: at(&reading, lower.as_ref(), upper.as_ref(), tail)?,
                    low,
                    high,
                    point,
                });
            }
            signal.push(pieces);
        }
        Ok(signal)
    }

    /// `eventually` (`always` when `universal`) with `window`, reading the
    /// future, or `once` (`historically`) reading the past.
    ///
    /// # Errors
    ///
    /// A stop of the check.
    pub(crate) fn unary(
        &self,
        f: &Signal,
        window: &Window,
        past: bool,
        universal: bool,
        meter: &HybridCheck<'_>,
    ) -> Checked<Signal> {
        let direction = if past {
            Direction::Past
        } else {
            Direction::Future
        };
        self.operator(
            f,
            f,
            window,
            direction,
            meter,
            |reading, lower, upper, tail| {
                let mut value = Tri::from_bool(universal);
                for stretch in reading {
                    if Self::meets(stretch, lower, upper, meter)? {
                        value = if universal {
                            value.and(stretch.values[0])
                        } else {
                            value.or(stretch.values[0])
                        };
                    }
                }
                if tail {
                    value = if universal {
                        value.and(Tri::Unknown)
                    } else {
                        value.or(Tri::Unknown)
                    };
                }
                Ok(value)
            },
        )
    }

    /// `p until q` with `window` reading the future, or `p since q` reading
    /// the past: some position `j` in the window has `q`, and every position
    /// from the reading position up to `j`, `j` excluded, has `p`.
    ///
    /// # Errors
    ///
    /// A stop of the check.
    pub(crate) fn binary(
        &self,
        p: &Signal,
        q: &Signal,
        window: &Window,
        past: bool,
        meter: &HybridCheck<'_>,
    ) -> Checked<Signal> {
        let direction = if past {
            Direction::Past
        } else {
            Direction::Future
        };
        self.operator(
            p,
            q,
            window,
            direction,
            meter,
            |reading, lower, upper, tail| {
                let mut value = Tri::False;
                let mut prefix = Tri::True;
                for stretch in reading {
                    let [p, q] = stretch.values;
                    if Self::meets(stretch, lower, upper, meter)? {
                        let here = if stretch.point {
                            q.and(prefix)
                        } else {
                            q.and(prefix).and(p)
                        };
                        value = value.or(here);
                    }
                    prefix = prefix.and(p);
                }
                if tail {
                    value = value.or(Tri::Unknown.and(prefix));
                }
                Ok(value)
            },
        )
    }

    /// The value of `signal` at the first position.
    ///
    /// # Errors
    ///
    /// A stop of the check.
    pub(crate) fn at_origin(&self, signal: &Signal, meter: &HybridCheck<'_>) -> Checked<Tri> {
        match (signal.first(), self.spans.first()) {
            (Some(pieces), Some(span)) => value_at(pieces, &span.low, meter),
            _ => Ok(Tri::Unknown),
        }
    }

    /// The value of `signal` at the instant `at` of segment `k`.
    ///
    /// # Errors
    ///
    /// A stop of the check.
    pub(crate) fn value(
        signal: &Signal,
        k: usize,
        at: &ExactReal,
        meter: &HybridCheck<'_>,
    ) -> Checked<Tri> {
        match signal.get(k) {
            Some(pieces) => value_at(pieces, at, meter),
            None => Ok(Tri::Unknown),
        }
    }
}
