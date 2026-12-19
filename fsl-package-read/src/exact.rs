// SPDX-License-Identifier: AGPL-3.0-or-later
//! Kernel values the reader builds under the caller's [`Bounds`] and
//! [`StorageBudget`], through the kernel's public bounded constructors. A
//! stop is the kernel's own and propagates unchanged.

use filament_exact::{
    Bounds, EffectiveId, Identifier, Integer, IntegerInterval, Origin, OriginalDeclarationKey,
    Outcome, Rational, RationalDomain, Role, SemanticStop, Stop, StorageBudget,
};

/// The value an outcome completed with, or the stop it stopped with.
pub(crate) fn completed<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

/// The constructed value, or `None` where the kernel refused the parts as
/// no such value (`refused`); every other stop propagates.
pub(crate) fn unless_refused<T>(
    result: Result<T, Stop>,
    refused: impl FnOnce(&SemanticStop) -> bool,
) -> Result<Option<T>, Stop> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(Stop::Semantic(stop)) if refused(&stop) => Ok(None),
        Err(stop) => Err(stop),
    }
}

/// `[lower, upper]`, or `None` when it is empty.
pub(crate) fn interval(
    lower: Integer,
    upper: Integer,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<IntegerInterval>, Stop> {
    unless_refused(
        IntegerInterval::construct(lower, upper, bounds, storage),
        |stop| matches!(stop, SemanticStop::EmptyIntegerInterval),
    )
}

/// The rational domain over `numerator` and `denominator`, or `None` when
/// the denominator interval reaches below one.
pub(crate) fn rational_domain(
    numerator: IntegerInterval,
    denominator: IntegerInterval,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<RationalDomain>, Stop> {
    unless_refused(
        RationalDomain::construct(numerator, denominator, bounds, storage),
        |stop| matches!(stop, SemanticStop::NonPositiveDenominatorBound),
    )
}

/// The reduced `numerator/denominator`, or `None` for a zero denominator.
pub(crate) fn ratio(
    numerator: &Integer,
    denominator: &Integer,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Rational>, Stop> {
    if denominator.is_zero() {
        return Ok(None);
    }
    Rational::from_parts(numerator, denominator, bounds, storage).map(Some)
}

/// `text` as an identifier, or `None` when it is not one.
pub(crate) fn identifier(
    text: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Identifier>, Stop> {
    unless_refused(
        Identifier::construct(text.to_owned(), bounds, storage),
        |stop| matches!(stop, SemanticStop::InvalidIdentifier),
    )
}

/// The canonical decimal integer `text`, or `None` when it is not one.
pub(crate) fn integer(
    text: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Integer>, Stop> {
    unless_refused(Integer::parse_canonical(text, bounds, storage), |stop| {
        matches!(stop, SemanticStop::IntegerSpelling)
    })
}

/// The occurrence `role`/`ordinal` of a checked node.
pub(crate) fn origin(
    role: &str,
    ordinal: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Origin, Stop> {
    let role = Role::construct(role.to_owned(), bounds, storage)?;
    Origin::construct(role, ordinal, bounds, storage)
}

/// The original declaration `package`/`node`.
pub(crate) fn original_key(
    package: &str,
    node: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<OriginalDeclarationKey, Stop> {
    OriginalDeclarationKey::construct(package.to_owned(), node.to_owned(), bounds, storage)
}

/// The effective identity `original` takes inside `owner`.
pub(crate) fn effective_id(
    owner: Option<&EffectiveId>,
    original: OriginalDeclarationKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<EffectiveId, Stop> {
    EffectiveId::construct(owner, original, bounds, storage)
}

/// `value/1`.
pub(crate) fn of_integer(
    value: &Integer,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Rational, Stop> {
    Rational::from_parts(value, &Integer::one(), bounds, storage)
}
