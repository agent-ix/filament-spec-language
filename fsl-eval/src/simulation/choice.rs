// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-188: one weighted choice of the `filament.simulation.sampler/v1`
//! generator (FSpec `proposals/filament-v1/definitions/simulation-sampler.md`,
//! "Uniform and weighted selection").
//!
//! A choice scales its positive exact rational weights to integers
//! `w_0, …, w_{k−1}` with total `n` by the least common multiple of their
//! denominators ([`Weights`]), then reads draws `v` at its [`ChoicePoint`]:
//! `v` is accepted when `v < n · ⌊2^256 / n⌋`, and the choice selects the
//! least index `i` with `v mod n < w_0 + … + w_i`. A uniform choice over `k`
//! items is the choice over `k` unit weights, so FR-101's step draw is this
//! function at choice index 0.

use filament_canonical::FixedShape;
use filament_exact::{
    evaluate_integer_arithmetic, Bounds, Integer, IntegerArithmetic, Needed, PhysicalStop,
    Rational, Stop, StorageBox, StorageBudget, StorageLease,
};
use ix_trace_rs::implements;
use serde::Serialize;

use crate::simulation::key::plain_digest;
use crate::temporal::Numbers;

/// Where a choice draws from: the run's seed, the trace's index within the
/// run, the step's index within the trace and the choice's index within the
/// step (FR-188; FSpec FR-181 "Digests").
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ChoicePoint {
    /// The run's seed.
    pub seed: u64,
    /// The trace's 0-based index within the run.
    pub trace: u64,
    /// The step's 0-based index within the trace.
    pub step: u64,
    /// The choice's 0-based index within the step.
    pub choice: u32,
}

/// One draw's JCS preimage: `{"choice":"<decimal>","draw":"<decimal>",
/// "seed":"<decimal>","step":"<decimal>","trace":"<decimal>"}` (FSpec
/// FR-181).
#[derive(Serialize, FixedShape)]
pub(crate) struct DrawPreimage {
    pub(crate) choice: String,
    pub(crate) draw: String,
    pub(crate) seed: String,
    pub(crate) step: String,
    pub(crate) trace: String,
}

impl DrawPreimage {
    /// The preimage of draw `draw` at `point`.
    pub(crate) fn at(point: ChoicePoint, draw: u64) -> Self {
        Self {
            choice: point.choice.to_string(),
            draw: draw.to_string(),
            seed: point.seed.to_string(),
            step: point.step.to_string(),
            trace: point.trace.to_string(),
        }
    }
}

/// The scaled total `N` of a choice's weights exceeds `2^256`, so the
/// generator's acceptance test accepts no draw and a draw would never end
/// (FR-188; FSpec FR-181-AC-14, `total-above-draw-range{total}`).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("the scaled weight total of {} bits exceeds 2^256", .total.magnitude_bits())]
pub struct TotalAboveDrawRange {
    /// The scaled total `N`, above `2^256`.
    pub total: StorageBox<Integer>,
}

/// Why a list of weights admits no choice (FR-188).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum WeightsRefusal {
    /// The list is empty: an empty item set ends a trace without a draw, so
    /// it is never a choice.
    #[error("a choice needs at least one weight")]
    Empty,
    /// The weight at `index` is zero or negative.
    #[error("weight {index} is not positive")]
    NotPositive {
        /// The weight's 0-based position in the list.
        index: usize,
    },
    /// The scaled total exceeds `2^256`, so no 256-bit draw is ever accepted
    /// (`n · ⌊2^256 / n⌋ = 0`).
    #[error(transparent)]
    TotalAboveDrawRange(TotalAboveDrawRange),
    /// The kernel stopped the exact arithmetic or the reservation of the
    /// scaled weights: no choice is decided.
    #[error("the choice stopped: {0:?}")]
    Stopped(Stop),
}

impl From<Stop> for WeightsRefusal {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// The integer weights of one choice: positive exact rationals scaled by the
/// least common multiple of their denominators, with their total `n` and the
/// acceptance bound `n · ⌊2^256 / n⌋` (FR-188).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Weights {
    /// `w_0, …, w_{k−1}`, in the caller's order.
    items: Items,
    /// `n`, the sum of the scaled weights; at least 1.
    total: StorageBox<Integer>,
    /// `n · ⌊2^256 / n⌋`: a draw below it is accepted.
    accept_below: StorageBox<Integer>,
}

/// The scaled weights of a choice. Unit weights are held as their count, so
/// a uniform choice selects `v mod n` directly: the least index whose
/// running sum of ones exceeds `v mod n` is `v mod n` itself.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Items {
    /// `count` weights of 1.
    Unit(usize),
    /// Any other positive integer weights.
    Scaled(StorageBox<Scaled>),
}

/// Scaled weights with the storage reserved for their buffer.
#[derive(Debug)]
struct Scaled {
    weights: Vec<Integer>,
    _buffer: StorageLease,
}

impl PartialEq for Scaled {
    fn eq(&self, other: &Self) -> bool {
        self.weights == other.weights
    }
}

impl Eq for Scaled {}

impl Items {
    fn len(&self) -> usize {
        match self {
            Self::Unit(count) => *count,
            Self::Scaled(scaled) => scaled.weights.len(),
        }
    }
}

/// An empty buffer of `count` integers, its bytes reserved before it grows.
fn integer_buffer(
    count: usize,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(Vec<Integer>, StorageLease), Stop> {
    bounds.poll()?;
    let bytes = count
        .checked_mul(std::mem::size_of::<Integer>())
        .ok_or_else(unrepresentable)?;
    let lease = storage.reserve(u64::try_from(bytes).map_err(|_| unrepresentable())?)?;
    let mut buffer = Vec::new();
    buffer.try_reserve_exact(count).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: bytes,
        })
    })?;
    Ok((buffer, lease))
}

fn unrepresentable() -> Stop {
    Stop::Physical(PhysicalStop::Capacity {
        requested: Needed::Unrepresentable,
    })
}

/// `2^exponent`.
fn power_of_two(exponent: u64, numbers: &Numbers<'_>) -> Result<Integer, Stop> {
    Integer::from(2_i64).pow(
        &Integer::from(exponent),
        numbers.bounds(),
        numbers.storage(),
    )
}

/// `high · 2^bits + low`.
fn join(
    high: &Integer,
    shift: &Integer,
    low: &Integer,
    numbers: &Numbers<'_>,
) -> Result<Integer, Stop> {
    let shifted = numbers.integer_multiply(high, shift)?;
    numbers.integer_add(&shifted, low)
}

impl Weights {
    /// Scale `weights` to integers by the least common multiple of their
    /// denominators.
    ///
    /// # Errors
    ///
    /// [`WeightsRefusal`] for an empty list, a weight that is not positive,
    /// a scaled total above `2^256`, or a kernel stop.
    pub fn new(
        weights: &[Rational],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, WeightsRefusal> {
        if let Some(index) = weights
            .iter()
            .position(|weight| weight.is_zero() || weight.numerator().is_negative())
        {
            return Err(WeightsRefusal::NotPositive { index });
        }
        let numbers = Numbers::under(bounds, storage);
        // `multiple / denominator` reduces to `p / q` with
        // `q = denominator / gcd`, so the least common multiple is
        // `multiple · q`.
        let mut multiple = Integer::one();
        for weight in weights {
            let reduced = numbers.ratio(&multiple, weight.denominator())?;
            multiple = numbers.integer_multiply(&multiple, reduced.denominator())?;
        }
        let (mut scaled, buffer) = integer_buffer(weights.len(), bounds, storage)?;
        for weight in weights {
            let (factor, _) = numbers.floor_divide(&multiple, weight.denominator())?;
            scaled.push(numbers.integer_multiply(weight.numerator(), &factor)?);
        }
        Self::from_scaled(
            Scaled {
                weights: scaled,
                _buffer: buffer,
            },
            bounds,
            storage,
        )
    }

    fn from_scaled(
        scaled: Scaled,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, WeightsRefusal> {
        let one = Integer::one();
        if scaled.weights.iter().all(|weight| *weight == one) {
            return Self::uniform(scaled.weights.len(), bounds, storage);
        }
        let numbers = Numbers::under(bounds, storage);
        let mut total = Integer::zero();
        for weight in &scaled.weights {
            total = numbers.integer_add(&total, weight)?;
        }
        let items = Items::Scaled(StorageBox::admitted(scaled, bounds, storage)?);
        Self::with_total(items, total, bounds, storage)
    }

    /// `count` unit weights: the uniform choice over `count` items.
    ///
    /// # Errors
    ///
    /// [`WeightsRefusal::Empty`] for `count = 0`, or a kernel stop;
    /// [`WeightsRefusal::TotalAboveDrawRange`] cannot arise, since `count`
    /// fits a `usize`.
    pub fn uniform(
        count: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, WeightsRefusal> {
        Self::with_total(Items::Unit(count), Integer::from(count), bounds, storage)
    }

    fn with_total(
        items: Items,
        total: Integer,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, WeightsRefusal> {
        if items.len() == 0 {
            return Err(WeightsRefusal::Empty);
        }
        let numbers = Numbers::under(bounds, storage);
        // Every scaled weight is positive, so a non-empty total is too.
        let range = power_of_two(256, &numbers)?;
        let (quotient, _) = numbers.floor_divide(&range, &total)?;
        if quotient.is_zero() {
            return Err(WeightsRefusal::TotalAboveDrawRange(TotalAboveDrawRange {
                total: StorageBox::admitted(total, bounds, storage)?,
            }));
        }
        let accept_below = numbers.integer_multiply(&quotient, &total)?;
        Ok(Self {
            items,
            total: StorageBox::admitted(total, bounds, storage)?,
            accept_below: StorageBox::admitted(accept_below, bounds, storage)?,
        })
    }

    /// The scaled integer weights, in the caller's order.
    ///
    /// # Errors
    ///
    /// The kernel stop of copying them.
    pub fn scaled(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(Vec<Integer>, StorageLease), Stop> {
        let (mut copies, lease) = integer_buffer(self.items.len(), bounds, storage)?;
        match &self.items {
            Items::Unit(count) => copies.extend(std::iter::repeat_with(Integer::one).take(*count)),
            Items::Scaled(scaled) => {
                for weight in &scaled.weights {
                    copies.push(weight.checked_copy(bounds, storage)?);
                }
            }
        }
        Ok((copies, lease))
    }

    /// How many items the choice is over.
    pub(crate) fn len(&self) -> usize {
        self.items.len()
    }

    /// Their total `n`.
    pub fn total(&self) -> &Integer {
        &self.total
    }

    /// Whether draw `v` is accepted: `v < n · ⌊2^256 / n⌋`.
    fn accepts(&self, v: &Integer) -> bool {
        *v < *self.accept_below
    }

    /// The least index `i` with `remainder < w_0 + … + w_i`.
    fn select(&self, remainder: &Integer, numbers: &Numbers<'_>) -> Result<usize, Stop> {
        let scaled = match &self.items {
            Items::Unit(_) => {
                return Ok(remainder
                    .to_u64()
                    .and_then(|index| usize::try_from(index).ok())
                    .expect("a remainder below a usize count fits a usize"));
            }
            Items::Scaled(scaled) => &scaled.weights,
        };
        let mut cumulative = Integer::zero();
        for (index, weight) in scaled.iter().enumerate() {
            cumulative = numbers.integer_add(&cumulative, weight)?;
            if *remainder < cumulative {
                return Ok(index);
            }
        }
        // `remainder < total`, the last cumulative sum, so the loop returns.
        Ok(scaled.len() - 1)
    }
}

/// A digest split into two unsigned halves, read as one big-endian Integer.
#[implements("FR-188-AC-2")]
fn big_endian_words(digest: [u8; 32], numbers: &Numbers<'_>) -> Result<Integer, Stop> {
    let [first, second, third, fourth] = digest_words(digest);
    let word = Integer::from(1_i128 << 64);
    let high = join(
        &Integer::from(first),
        &word,
        &Integer::from(second),
        numbers,
    )?;
    let low = join(
        &Integer::from(third),
        &word,
        &Integer::from(fourth),
        numbers,
    )?;
    let half = power_of_two(128, numbers)?;
    join(&high, &half, &low, numbers)
}

/// A draw digest read as a big-endian unsigned 256-bit integer.
#[implements("FR-188-AC-2")]
fn big_endian(digest: [u8; 32], numbers: &Numbers<'_>) -> Result<Integer, Stop> {
    big_endian_words(digest, numbers)
}

/// Read one digest as four big-endian words.
#[implements("FR-188-AC-2")]
fn digest_words(digest: [u8; 32]) -> [u64; 4] {
    core::array::from_fn(|index| {
        let start = index * 8;
        u64::from_be_bytes(
            digest[start..start + 8]
                .try_into()
                .expect("each digest word has 8 bytes"),
        )
    })
}

/// Whether the 256-bit digest is below the largest multiple of `total` in
/// the draw range. For small totals the bound has the form `2^256 - r`, so
/// its four words can be compared directly without materializing an Integer.
#[implements("FR-188-AC-2")]
fn accepts_fixed(words: [u64; 4], total: u64) -> bool {
    debug_assert!(total > 0);
    let modulus = u128::from(total);
    let two_to_64 = (u128::from(1_u64) << 64) % modulus;
    let remainder = (0..4).fold(1_u128, |value, _| value * two_to_64 % modulus) as u64;
    if remainder == 0 {
        return true;
    }
    let bound = [u64::MAX, u64::MAX, u64::MAX, 0_u64.wrapping_sub(remainder)];
    words < bound
}

/// The accepted digest's remainder modulo a `u64` total, computed a word at
/// a time. `remainder < total`, so the concatenation fits in `u128`.
#[implements("FR-188-AC-2")]
fn remainder_fixed(words: [u64; 4], total: u64) -> u64 {
    let modulus = u128::from(total);
    words.iter().fold(0_u128, |remainder, word| {
        ((remainder << 64) | u128::from(*word)) % modulus
    }) as u64
}

/// Select a scaled item using the same cumulative boundary as [`Weights::select`].
#[implements("FR-188-AC-2")]
fn select_fixed(items: &Items, remainder: u64) -> Option<usize> {
    match items {
        Items::Unit(_) => usize::try_from(remainder).ok(),
        Items::Scaled(scaled) => {
            let mut cumulative = 0_u64;
            for (index, weight) in scaled.weights.iter().enumerate() {
                cumulative = cumulative.checked_add(weight.to_u64()?)?;
                if remainder < cumulative {
                    return Some(index);
                }
            }
            None
        }
    }
}

/// Try an exact weighted draw using fixed-width arithmetic when the total and
/// every cumulative weight fit in `u64`.
#[implements("FR-188-AC-2")]
fn choose_fixed(at: ChoicePoint, weights: &Weights) -> Option<(usize, u64)> {
    if weights.items.len() == 1 {
        return Some((0, 0));
    }
    let total = weights.total.to_u64()?;
    let mut draw = 0_u64;
    loop {
        let words = digest_words(plain_digest(&DrawPreimage::at(at, draw)));
        draw = draw.wrapping_add(1);
        if !accepts_fixed(words, total) {
            continue;
        }
        let remainder = remainder_fixed(words, total);
        return Some((select_fixed(&weights.items, remainder)?, draw));
    }
}

/// The index `weights` selects at `at`, and how many draw digests the
/// selection computed: none for a one-item choice.
#[implements("FR-188-AC-2")]
pub(crate) fn choose(
    at: ChoicePoint,
    weights: &Weights,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(usize, u64), Stop> {
    bounds.poll()?;
    if weights.items.len() == 1 {
        return Ok((0, 0));
    }
    if let Some(choice) = choose_fixed(at, weights) {
        return Ok(choice);
    }
    choose_big(at, weights, bounds, storage)
}

/// Arbitrary-precision path for totals that do not fit the fixed-width draw.
#[implements("FR-188-AC-2")]
fn choose_big(
    at: ChoicePoint,
    weights: &Weights,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(usize, u64), Stop> {
    if weights.items.len() == 1 {
        return Ok((0, 0));
    }
    let numbers = Numbers::under(bounds, storage);
    let mut draw: u64 = 0;
    loop {
        bounds.poll()?;
        let v = big_endian(plain_digest(&DrawPreimage::at(at, draw)), &numbers)?;
        // A digest computed is a draw used, accepted or rejected.
        draw = draw.wrapping_add(1);
        if weights.accepts(&v) {
            let (_, remainder) = numbers.floor_divide(&v, &weights.total)?;
            return Ok((weights.select(&remainder, &numbers)?, draw));
        }
    }
}

/// Uniformly select an index from an arbitrary positive integer-sized domain
/// using the sampler draw stream. Domains wider than one digest concatenate
/// enough consecutive draw values to cover `count` without truncation.
///
/// `None` for an empty or negative domain.
///
/// # Errors
///
/// The kernel stop of the exact arithmetic.
pub(crate) fn choose_integer(
    at: ChoicePoint,
    count: &Integer,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<(Integer, u64)>, Stop> {
    if count.is_negative() || count.is_zero() {
        return Ok(None);
    }
    if *count == Integer::one() {
        return Ok(Some((Integer::zero(), 0)));
    }
    let numbers = Numbers::under(bounds, storage);
    let last = crate::value::stop::into_stop(evaluate_integer_arithmetic(
        IntegerArithmetic::Subtract(count, &Integer::one()),
        None,
        bounds,
        storage,
    ))?;
    let digests_per_choice = last.magnitude_bits().div_ceil(256);
    let Some(bits) = digests_per_choice.checked_mul(256) else {
        return Err(unrepresentable());
    };
    let range = power_of_two(bits, &numbers)?;
    let (quotient, _) = numbers.floor_divide(&range, count)?;
    let accept_below = numbers.integer_multiply(&quotient, count)?;
    let digest_range = power_of_two(256, &numbers)?;
    let mut draw = 0_u64;
    loop {
        bounds.poll()?;
        let mut value = Integer::zero();
        for _ in 0..digests_per_choice {
            let digest = big_endian(plain_digest(&DrawPreimage::at(at, draw)), &numbers)?;
            let Some(next) = draw.checked_add(1) else {
                return Ok(None);
            };
            draw = next;
            value = join(&value, &digest_range, &digest, &numbers)?;
        }
        if value < accept_below {
            let (_, remainder) = numbers.floor_divide(&value, count)?;
            return Ok(Some((remainder, draw)));
        }
    }
}

/// [`weighted_choice`], with how many draw digests it computed: none when
/// the weights are refused or there is one of them.
pub(crate) fn weighted_choice_counted(
    at: ChoicePoint,
    weights: &[Rational],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> (Result<usize, WeightsRefusal>, u64) {
    // One weight selects index 0 with no digest and no total to bound
    // (FR-188), whatever its size.
    if let [weight] = weights {
        if weight.is_zero() || weight.numerator().is_negative() {
            return (Err(WeightsRefusal::NotPositive { index: 0 }), 0);
        }
        return (
            bounds.poll().map(|()| 0).map_err(WeightsRefusal::Stopped),
            0,
        );
    }
    let drawn = Weights::new(weights, bounds, storage)
        .and_then(|weights| choose(at, &weights, bounds, storage).map_err(WeightsRefusal::Stopped));
    match drawn {
        Ok((index, digests)) => (Ok(index), digests),
        Err(refusal) => (Err(refusal), 0),
    }
}

/// One exact uniform value on the `2^-q` grid, from one sampler choice
/// digest (FR-254, SS-2). The range divides `2^256` for every supported
/// exponent, so reduction modulo the range is unbiased.
///
/// `None` for `q` above 256.
///
/// # Errors
///
/// The kernel stop of the exact arithmetic.
pub(crate) fn uniform_grid_value(
    at: ChoicePoint,
    q: u32,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Rational>, Stop> {
    if q > 256 {
        return Ok(None);
    }
    let numbers = Numbers::under(bounds, storage);
    if q == 0 {
        return numbers.zero().map(Some);
    }
    let range = power_of_two(u64::from(q), &numbers)?;
    let value = big_endian(plain_digest(&DrawPreimage::at(at, 0)), &numbers)?;
    let (_, remainder) = numbers.floor_divide(&value, &range)?;
    numbers.ratio(&remainder, &range).map(Some)
}

/// The index of `weights` the generator selects at `at` (FR-188): the
/// weights scaled to integers by the least common multiple of their
/// denominators, each index selected with probability exactly its scaled
/// weight over their total. Exact, reproducible from the seed and
/// independent of every other choice point. A one-item choice selects index
/// 0 and computes no digest.
///
/// # Errors
///
/// [`WeightsRefusal::TotalAboveDrawRange`] when the scaled total of two or
/// more weights exceeds `2^256`, before any digest is computed;
/// [`WeightsRefusal::Empty`] or
/// [`WeightsRefusal::NotPositive`] for a list that is not one of positive
/// weights; [`WeightsRefusal::Stopped`] for a kernel stop.
pub fn weighted_choice(
    at: ChoicePoint,
    weights: &[Rational],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<usize, WeightsRefusal> {
    weighted_choice_counted(at, weights, bounds, storage).0
}

/// The sampler's index for `count` unit weights, without allocating the
/// weight list. A single item selects index zero without a draw.
///
/// # Errors
///
/// A stop from the caller's bounds or storage owner.
#[implements("FR-188-AC-2", "FR-1055-AC-2")]
pub fn uniform_choice(
    at: ChoicePoint,
    count: std::num::NonZeroUsize,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<usize, WeightsRefusal> {
    if count.get() == 1 {
        bounds.poll()?;
        return Ok(0);
    }
    let weights = Weights::uniform(count.get(), bounds, storage)?;
    Ok(choose(at, &weights, bounds, storage)?.0)
}

#[cfg(test)]
mod tests {
    use filament_exact::{Cancel, StorageClass, ValueLimits};
    use ix_trace_rs::trace;

    use super::*;

    fn test_context() -> (Bounds, StorageBudget) {
        let limits = ValueLimits {
            integer_bits: 4096,
            decimal_digits: 4096,
            scale_expansion: 4096,
            text_input_bytes: 4096,
            text_scalars: 4096,
            normalized_scalars: 4096,
            unit_edges: 64,
            value_occurrences: 4096,
        };
        (
            Bounds::new(limits, Cancel::new()),
            StorageBudget::new(StorageClass::Workspace, 1 << 28),
        )
    }

    fn integers(values: &[u64]) -> Vec<Integer> {
        values.iter().copied().map(Integer::from).collect()
    }

    /// `2^exponent + offset` for a small signed `offset`.
    fn power_plus(exponent: u64, offset: i64, numbers: &Numbers<'_>) -> Integer {
        let power = power_of_two(exponent, numbers).expect("within the test limits");
        numbers
            .integer_add(&power, &Integer::from(offset))
            .expect("within the test limits")
    }

    fn weights_of(values: Vec<Integer>) -> Result<Weights, WeightsRefusal> {
        let (bounds, storage) = test_context();
        let (mut scaled, buffer) =
            integer_buffer(values.len(), &bounds, &storage).expect("a small buffer");
        scaled.extend(values);
        Weights::from_scaled(
            Scaled {
                weights: scaled,
                _buffer: buffer,
            },
            &bounds,
            &storage,
        )
    }

    fn uniform(count: usize) -> Weights {
        let (bounds, storage) = test_context();
        Weights::uniform(count, &bounds, &storage).expect("a non-empty choice")
    }

    fn drawn(at: ChoicePoint, weights: &Weights) -> (usize, u64) {
        let (bounds, storage) = test_context();
        choose(at, weights, &bounds, &storage).expect("within the test limits")
    }

    fn counted(at: ChoicePoint, weights: &[Rational]) -> (Result<usize, WeightsRefusal>, u64) {
        let (bounds, storage) = test_context();
        weighted_choice_counted(at, weights, &bounds, &storage)
    }

    fn digest_value(point: ChoicePoint) -> Integer {
        let (bounds, storage) = test_context();
        let numbers = Numbers::under(&bounds, &storage);
        big_endian(plain_digest(&DrawPreimage::at(point, 0)), &numbers)
            .expect("within the test limits")
    }

    fn whole(value: &Integer) -> Rational {
        let (bounds, storage) = test_context();
        Numbers::under(&bounds, &storage)
            .rational(value)
            .expect("within the test limits")
    }

    fn choose_slow(at: ChoicePoint, weights: &Weights) -> (usize, u64) {
        if weights.items.len() == 1 {
            return (0, 0);
        }
        let (bounds, storage) = test_context();
        let numbers = Numbers::under(&bounds, &storage);
        let mut draw = 0_u64;
        loop {
            let value = big_endian(plain_digest(&DrawPreimage::at(at, draw)), &numbers)
                .expect("within the test limits");
            draw = draw.wrapping_add(1);
            if weights.accepts(&value) {
                let (_, remainder) = numbers
                    .floor_divide(&value, &weights.total)
                    .expect("within the test limits");
                let index = weights
                    .select(&remainder, &numbers)
                    .expect("within the test limits");
                return (index, draw);
            }
        }
    }

    /// FR-188-AC-2: the digest's two big-endian 128-bit halves form the same
    /// unsigned integer without narrowing or changing byte order.
    #[trace("TC-623", "FR-188-AC-2")]
    #[test]
    fn digest_words_form_the_unsigned_big_endian_integer() {
        let (bounds, storage) = test_context();
        let numbers = Numbers::under(&bounds, &storage);
        let words = |digest| big_endian_words(digest, &numbers).expect("within the test limits");
        let digest = core::array::from_fn(|index| index as u8);
        let expected = digest.iter().fold(Integer::zero(), |value, byte| {
            join(
                &value,
                &Integer::from(256_u64),
                &Integer::from(u64::from(*byte)),
                &numbers,
            )
            .expect("within the test limits")
        });
        assert_eq!(words(digest), expected);
        assert_eq!(words([0; 32]), Integer::zero());
        let mut high_bit = [0; 32];
        high_bit[0] = 0x80;
        assert_eq!(words(high_bit), power_plus(255, 0, &numbers));
    }

    /// FR-188-AC-2: the fixed-width weighted path maps the same draw bytes to
    /// the same item and digest count as the exact integer path.
    #[trace("TC-623", "FR-188-AC-2")]
    #[test]
    fn fixed_width_choices_match_the_exact_integer_path() {
        let weights = [
            weights_of(integers(&[1, 2])).expect("total 3"),
            weights_of(integers(&[3, 4, 5])).expect("total 12"),
            uniform(7),
        ];
        for weights in &weights {
            for trace in 0..128 {
                let point = at(trace);
                assert_eq!(
                    choose_fixed(point, weights),
                    Some(choose_slow(point, weights))
                );
            }
        }
    }

    /// FR-188-AC-2: the fixed-width rejection bound excludes exactly the
    /// final `2^256 mod n` values and accepts its predecessor.
    #[trace("TC-623", "FR-188-AC-2")]
    #[test]
    fn fixed_width_acceptance_matches_the_exact_draw_range_bound() {
        let last = [u64::MAX; 4];
        let predecessor = [u64::MAX, u64::MAX, u64::MAX, u64::MAX - 1];
        assert!(!accepts_fixed(last, 3));
        assert!(accepts_fixed(predecessor, 3));
        assert!(accepts_fixed(last, 2));
    }

    /// FR-188-AC-2: the acceptance bound at `n = 7` is the real
    /// `n · ⌊2^256 / 7⌋`: one below it is accepted and it is not.
    #[trace("TC-623", "FR-188-AC-2")]
    #[test]
    fn the_acceptance_bound_is_the_largest_multiple_of_n_in_range() {
        let (bounds, storage) = test_context();
        let numbers = Numbers::under(&bounds, &storage);
        let weights = uniform(7);
        let range = power_plus(256, 0, &numbers);
        let (_, excess) = numbers
            .floor_divide(&range, &Integer::from(7_u64))
            .expect("within the test limits");
        // `range - excess` is `7 · ⌊range / 7⌋`.
        let (quotient, _) = numbers
            .floor_divide(&range, &Integer::from(7_u64))
            .expect("within the test limits");
        let bound = numbers
            .integer_multiply(&quotient, &Integer::from(7_u64))
            .expect("within the test limits");
        let below = numbers
            .integer_add(&bound, &Integer::from(-1_i64))
            .expect("within the test limits");
        assert!(!excess.is_zero());
        assert_eq!(*weights.accept_below, bound);
        assert!(weights.accepts(&below));
        assert!(!weights.accepts(&bound));
    }

    /// A total that divides `2^256` accepts every draw.
    #[trace("TC-623", "FR-188-AC-2")]
    #[test]
    fn a_power_of_two_total_accepts_every_draw() {
        let (bounds, storage) = test_context();
        let numbers = Numbers::under(&bounds, &storage);
        let weights = weights_of(integers(&[1, 3])).expect("n = 4");
        assert_eq!(*weights.accept_below, power_plus(256, 0, &numbers));
    }

    /// The selection is the least index whose running sum exceeds the
    /// remainder: weights `(2, 1, 3)` map `0, 1 → 0`, `2 → 1`, `3, 4, 5 → 2`.
    #[trace("TC-623", "FR-188-AC-2")]
    #[test]
    fn a_remainder_selects_the_least_covering_index() {
        let (bounds, storage) = test_context();
        let numbers = Numbers::under(&bounds, &storage);
        let weights = weights_of(integers(&[2, 1, 3])).expect("n = 6");
        let selected: Vec<usize> = (0..6u64)
            .map(|remainder| {
                weights
                    .select(&Integer::from(remainder), &numbers)
                    .expect("within the test limits")
            })
            .collect();
        assert_eq!(selected, [0, 0, 1, 2, 2, 2]);
    }

    /// A total above `2^256` is refused rather than looping forever; `2^256`
    /// itself is admitted.
    #[trace("TC-623")]
    #[test]
    fn a_total_above_the_draw_range_is_refused() {
        let (bounds, storage) = test_context();
        let numbers = Numbers::under(&bounds, &storage);
        assert!(weights_of(vec![power_plus(256, -1, &numbers), Integer::one()]).is_ok());
        let refusal = weights_of(vec![power_plus(256, 0, &numbers), Integer::one()]);
        let Err(WeightsRefusal::TotalAboveDrawRange(refusal)) = refusal else {
            panic!("expected a total above the draw range: {refusal:?}");
        };
        assert_eq!(*refusal.total, power_plus(256, 1, &numbers));
    }

    /// A one-item choice computes no digest; a two-item one computes one or
    /// more.
    #[trace("TC-623")]
    #[test]
    fn a_one_item_choice_draws_nothing() {
        let at = at(0);
        assert_eq!(drawn(at, &uniform(1)), (0, 0));
        assert!(drawn(at, &uniform(2)).1 >= 1);
    }

    /// A cancelled choice ends as the stop, never as an index or a weight
    /// refusal.
    #[test]
    fn a_cancelled_choice_is_a_stop() {
        let (bounds, storage) = test_context();
        bounds
            .cancel()
            .cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(
            weighted_choice(at(0), &[whole(&Integer::one())], &bounds, &storage),
            Err(WeightsRefusal::Stopped(_))
        ));
        assert!(matches!(
            Weights::uniform(2, &bounds, &storage),
            Err(WeightsRefusal::Stopped(_))
        ));
    }

    /// FR-190-AC-21: model-based assignments use the same sampler preimage,
    /// with each parameter at choice position `p` on step zero.
    #[trace("FSpec-TC-1600", "FSpec-FR-190-AC-21")]
    #[test]
    fn integer_domain_choices_match_the_pinned_sampler_vectors() {
        let (bounds, storage) = test_context();
        let numbers = Numbers::under(&bounds, &storage);
        let pick = |trace, count: &Integer| {
            let point = ChoicePoint {
                seed: 7,
                trace,
                step: 0,
                choice: 0,
            };
            choose_integer(point, count, &bounds, &storage)
                .expect("within the test limits")
                .expect("a non-empty domain")
        };

        let (integer_index, integer_draws) = pick(5, &Integer::from(511_u64));
        assert_eq!(integer_index, Integer::from(116_u64));
        assert_eq!(integer_draws, 1);

        let text_count =
            Integer::parse_canonical("1236687452161", numbers.bounds(), numbers.storage())
                .expect("exact count");
        let (text_index, text_draws) = pick(10, &text_count);
        assert_eq!(
            text_index,
            Integer::parse_canonical("968414557300", numbers.bounds(), numbers.storage())
                .expect("exact index")
        );
        assert_eq!(text_draws, 1);

        let (_, wide_draws) = pick(10, &power_plus(300, 0, &numbers));
        assert_eq!(wide_draws, 2);
    }

    fn at(trace: u64) -> ChoicePoint {
        ChoicePoint {
            seed: 424_242,
            trace,
            step: 0,
            choice: 0,
        }
    }

    /// FR-188-AC-7: weights that are empty, hold a zero or hold a negative
    /// are refused with the offending index, and no digest is computed.
    #[trace("TC-623", "FR-188-AC-7")]
    #[test]
    fn weights_that_are_not_positive_are_refused_with_no_digest() {
        let weight = |numerator: i64| whole(&Integer::from(numerator));
        assert_eq!(counted(at(0), &[]), (Err(WeightsRefusal::Empty), 0));
        assert_eq!(
            counted(at(0), &[weight(1), weight(0)]),
            (Err(WeightsRefusal::NotPositive { index: 1 }), 0)
        );
        assert_eq!(
            counted(at(0), &[weight(1), weight(-1)]),
            (Err(WeightsRefusal::NotPositive { index: 1 }), 0)
        );
    }

    /// FR-188-AC-5: weights `(2^256 − 1, 1)` scale to the total `2^256`,
    /// which accepts every draw: each choice computes exactly one digest and
    /// selects index 1 only when `v` is the last value below `2^256`.
    #[trace("TC-623", "FR-188-AC-5")]
    #[test]
    fn a_total_of_two_to_the_256_accepts_every_draw() {
        let (bounds, storage) = test_context();
        let numbers = Numbers::under(&bounds, &storage);
        let first = power_plus(256, -1, &numbers);
        let weights = [whole(&first), whole(&Integer::one())];
        for trace in 0..50 {
            let (selected, digests) = counted(at(trace), &weights);
            assert_eq!(digests, 1, "trace {trace}");
            let v = digest_value(at(trace));
            assert_eq!(selected, Ok(usize::from(v >= first)), "trace {trace}");
        }
    }

    /// FR-188-AC-5: weights `(2^256, 1)` in canonical value order (FSpec
    /// TC-354 SM-09) are refused `TotalAboveDrawRange{total: 2^256 + 1}`
    /// with no digest computed.
    #[trace("TC-623", "FR-188-AC-5")]
    #[test]
    fn weights_above_the_draw_range_refuse_before_any_digest() {
        let (bounds, storage) = test_context();
        let numbers = Numbers::under(&bounds, &storage);
        let weights = [whole(&power_plus(256, 0, &numbers)), whole(&Integer::one())];
        let (refusal, digests) = counted(at(0), &weights);
        let Err(WeightsRefusal::TotalAboveDrawRange(refusal)) = refusal else {
            panic!("expected a total above the draw range: {refusal:?}");
        };
        assert_eq!(*refusal.total, power_plus(256, 1, &numbers));
        assert_eq!(digests, 0);
    }

    /// FR-188-AC-4: `weighted_choice` over one weight returns 0 with no
    /// digest computed.
    #[trace("TC-623", "FR-188-AC-4")]
    #[test]
    fn one_weight_selects_index_zero_without_a_digest() {
        let (bounds, storage) = test_context();
        let numbers = Numbers::under(&bounds, &storage);
        let weights = [whole(&Integer::from(7_u64))];
        assert_eq!(counted(at(0), &weights), (Ok(0), 0));
        // One weight above 2^256 has no total to bound: still index 0.
        let huge = [whole(&power_plus(300, 0, &numbers))];
        assert_eq!(counted(at(0), &huge), (Ok(0), 0));
    }

    /// The unit-weight fast path selects exactly what the running-sum
    /// selection over the same ones selects.
    #[trace("TC-623", "FR-188-AC-2")]
    #[test]
    fn unit_weights_select_as_the_running_sum_over_ones() {
        let (bounds, storage) = test_context();
        for count in [2usize, 3, 5, 7] {
            let fast = uniform(count);
            let (mut ones, buffer) =
                integer_buffer(count, &bounds, &storage).expect("a small buffer");
            ones.extend(std::iter::repeat_with(Integer::one).take(count));
            let scaled = Scaled {
                weights: ones,
                _buffer: buffer,
            };
            let slow = Weights::with_total(
                Items::Scaled(
                    StorageBox::admitted(scaled, &bounds, &storage).expect("a small box"),
                ),
                Integer::from(count),
                &bounds,
                &storage,
            )
            .expect("items");
            for trace in 0..200 {
                let point = at(trace);
                assert_eq!(drawn(point, &fast), drawn(point, &slow), "n = {count}");
            }
        }
    }
}
