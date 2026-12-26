// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-192 integer division profiles over the real `value` boundary.
//!
//! The signed table and DIV-01–DIV-13 exercise every closed division law;
//! every `DefinitionRef` is built from the catalog's own entries rather than
//! authored ad hoc.

use filament_checked::integer_division::AdmittedIntegerDivision;

use filament_exact::{
    modulo, Bounds, Cancel, CancelCause, DivisionMember, DivisionProfile, Integer, IntegerDomain,
    IntegerInterval, LimitKind, Needed, Outcome, Refusal, SemanticStop, Stop, StorageBudget,
    StorageClass, Undefined, ValueLimits,
};
use filament_semantic_value::definition::{PackageCause, PackageRefusal, PackageRefusalCode};
use fsl_semantics::check::admit_integer_division;
use fsl_semantics::check::test_support::TestExec;
use fsl_semantics::value::{divide, DefinitionReference, DefinitionRole};
use ix_trace_rs::trace;

const UNLIMITED: ValueLimits = ValueLimits {
    integer_bits: u64::MAX,
    decimal_digits: u64::MAX,
    scale_expansion: u64::MAX,
    text_input_bytes: u64::MAX,
    text_scalars: u64::MAX,
    normalized_scalars: u64::MAX,
    unit_edges: u64::MAX,
    value_occurrences: u64::MAX,
};

/// Bounds and storage for operations under a named value limit.
struct Limited {
    bounds: Bounds,
    storage: StorageBudget,
}

impl Limited {
    fn new(limits: ValueLimits) -> Self {
        Self::with_cancel(limits, Cancel::new())
    }

    /// Unlimited values under a handle already set to `Requested`.
    fn cancelled() -> Self {
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        Self::with_cancel(UNLIMITED, cancel)
    }

    fn with_cancel(limits: ValueLimits, cancel: Cancel) -> Self {
        Self {
            bounds: Bounds::new(limits, cancel),
            storage: StorageBudget::new(StorageClass::Builder, 1 << 30),
        }
    }
}

fn division_by_zero<T>() -> Outcome<T> {
    Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
        Undefined::DivisionByZero,
    )))
}

fn refused<T>(refusal: Refusal) -> Outcome<T> {
    Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(refusal)))
}

/// Whether `outcome` stopped on the integer-bits limit `bound`, needing at
/// least `needed_bits`.
fn stopped_on_bits<T>(outcome: &Outcome<T>, bound: u64, needed_bits: u64) -> bool {
    matches!(
        outcome,
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::IntegerBits,
            bound: max,
            needed: Needed::Exact(n) | Needed::AtLeast(n),
        }) if *max == bound && *n >= needed_bits
    )
}

fn stopped_cancelled<T>(outcome: &Outcome<T>) -> bool {
    matches!(
        outcome,
        Outcome::Stopped(Stop::Cancelled {
            cause: CancelCause::Requested
        })
    )
}

fn role(profile: DivisionProfile) -> DefinitionRole {
    match profile {
        DivisionProfile::Truncating => DefinitionRole::IntegerDivisionTruncating,
        DivisionProfile::Floor => DefinitionRole::IntegerDivisionFloor,
        DivisionProfile::Euclidean => DefinitionRole::IntegerDivisionEuclidean,
    }
}

/// The [`DefinitionReference`] associated with the closed `role`.
fn reference(role: DefinitionRole) -> DefinitionReference {
    role.reference()
}

fn admitted(profile: DivisionProfile) -> AdmittedIntegerDivision {
    let admitted = admit_integer_division(&[reference(role(profile))], None).unwrap();
    assert_eq!(admitted.profile(), profile);
    assert_eq!(
        reference(role(profile)).identity,
        profile.definition_identity()
    );
    admitted
}

fn int(value: &Integer) -> i128 {
    crate::kernel::integer_text(value).parse().unwrap()
}

fn big(value: i128) -> Integer {
    Integer::from(value)
}

fn run(
    profile: DivisionProfile,
    member: DivisionMember,
    a: i128,
    b: i128,
    domain: &IntegerDomain,
) -> Outcome<Integer> {
    let exec = TestExec::roomy();
    divide(
        &admitted(profile),
        member,
        &big(a),
        &big(b),
        domain,
        exec.bounds(),
        exec.storage(),
    )
}

fn completed(outcome: Outcome<Integer>) -> i128 {
    match outcome {
        Outcome::Completed(result) => int(&result),
        other => panic!("expected a completed member, got {other:?}"),
    }
}

/// `(a div b, a rem b)` under `profile`, each exposed on its own over the
/// mathematical domain.
fn pair(profile: DivisionProfile, a: i128, b: i128) -> (i128, i128) {
    let member = |member| completed(run(profile, member, a, b, &IntegerDomain::Mathematical));
    (
        member(DivisionMember::Quotient),
        member(DivisionMember::Remainder),
    )
}

/// Independent law check: identity plus the profile's remainder constraint.
fn assert_law(profile: DivisionProfile, a: i128, b: i128, (q, r): (i128, i128)) {
    assert_eq!(a, b * q + r, "{profile:?} ({a},{b})");
    assert!(r.abs() < b.abs(), "{profile:?} ({a},{b})");
    match profile {
        DivisionProfile::Truncating => assert!(r == 0 || (r < 0) == (a < 0)),
        DivisionProfile::Floor => assert!(r == 0 || (r < 0) == (b < 0)),
        DivisionProfile::Euclidean => assert!(r >= 0),
    }
}

#[trace("FSpec-TC-192", "FSpec-FR-147-AC-1", "FSpec-FR-147-AC-4")]
#[test]
fn signed_table_distinguishes_the_three_laws() {
    let operands = [(7, 3), (7, -3), (-7, 3), (-7, -3)];
    let table = [
        (
            DivisionProfile::Truncating,
            [(2, 1), (-2, 1), (-2, -1), (2, -1)],
        ),
        (DivisionProfile::Floor, [(2, 1), (-3, -2), (-3, 2), (2, -1)]),
        (
            DivisionProfile::Euclidean,
            [(2, 1), (-2, 1), (-3, 2), (3, 2)],
        ),
    ];
    for (profile, expected) in table {
        for ((a, b), cell) in operands.into_iter().zip(expected) {
            let actual = pair(profile, a, b);
            assert_eq!(actual, cell, "{profile:?} ({a},{b})");
            assert_law(profile, a, b, actual);
        }
    }
}

#[trace("FSpec-TC-192", "FSpec-FR-147-AC-2", "FSpec-FR-147-AC-5")]
#[test]
fn div_01_zero_divisors_are_undefined_for_every_law_and_mod() {
    for profile in DivisionProfile::ALL {
        for a in [-7, 0, 7] {
            let exec = TestExec::roomy();
            assert_eq!(
                divide(
                    &admitted(profile),
                    DivisionMember::Quotient,
                    &big(a),
                    &big(0),
                    &IntegerDomain::Mathematical,
                    exec.bounds(),
                    exec.storage()
                ),
                division_by_zero()
            );
            assert_eq!(
                modulo(
                    &big(a),
                    &big(0),
                    &IntegerDomain::Mathematical,
                    exec.bounds(),
                    exec.storage()
                ),
                division_by_zero()
            );
        }
    }
}

#[trace("FSpec-TC-192", "FSpec-FR-147-AC-5")]
#[test]
fn div_02_div_03_mod_is_euclidean_and_non_euclidean_claims_refuse() {
    for profile in DivisionProfile::ALL {
        // Selecting any div/rem law leaves mod unchanged.
        let _selected = admitted(profile);
        for ((a, b), expected) in [((-7, 3), 2), ((7, -3), 1), ((-7, -3), 2), ((7, 3), 1)] {
            let exec = TestExec::roomy();
            let outcome = modulo(
                &big(a),
                &big(b),
                &IntegerDomain::Mathematical,
                exec.bounds(),
                exec.storage(),
            );
            assert_eq!(outcome.completed().map(|r| int(&r)), Some(expected));
        }
    }
    let euclidean = reference(DefinitionRole::IntegerDivisionEuclidean);
    for law in [
        DivisionProfile::Truncating,
        DivisionProfile::Floor,
        DivisionProfile::Euclidean,
    ] {
        assert!(admit_integer_division(&[reference(role(law))], Some(&euclidean)).is_ok());
    }
    for claim in [
        DefinitionRole::IntegerDivisionTruncating,
        DefinitionRole::IntegerDivisionFloor,
    ] {
        assert_eq!(
            admit_integer_division(
                &[reference(DefinitionRole::IntegerDivisionFloor)],
                Some(&reference(claim))
            ),
            Err(PackageRefusal {
                code: PackageRefusalCode::InvalidPackage,
                cause: PackageCause::IncompatibleDefinition,
            })
        );
    }
}

fn signed_64_interval() -> IntegerInterval {
    crate::kernel::interval(big(i128::from(i64::MIN)), big(i128::from(i64::MAX)))
        .expect("an ordered interval")
}

fn signed_64() -> IntegerDomain {
    IntegerDomain::Bounded(signed_64_interval())
}

#[trace(
    "FR-495-AC-2",
    "FSpec-TC-192",
    "FSpec-FR-147-AC-1",
    "FSpec-FR-147-AC-4",
    "FSpec-FR-147-AC-9"
)]
#[test]
fn div_04_div_06_mathematical_and_signed_64_domains() {
    let (min, max) = (i128::from(i64::MIN), i128::from(i64::MAX));
    for profile in DivisionProfile::ALL {
        assert_eq!(pair(profile, min, -1), (9_223_372_036_854_775_808, 0));
        // Only the exposed member must be in the domain: `min div -1` is
        // outside signed 64, `min rem -1` is 0 and inside.
        let exec = TestExec::roomy();
        assert_eq!(
            divide(
                &admitted(profile),
                DivisionMember::Quotient,
                &big(min),
                &big(-1),
                &signed_64(),
                exec.bounds(),
                exec.storage()
            ),
            refused(Refusal::DivisionOutOfDomain {
                domain: crate::kernel::boxed(signed_64_interval()),
                member: DivisionMember::Quotient,
            })
        );
        assert_eq!(
            completed(run(
                profile,
                DivisionMember::Remainder,
                min,
                -1,
                &signed_64()
            )),
            0
        );
        for member in [DivisionMember::Quotient, DivisionMember::Remainder] {
            let expected = match member {
                DivisionMember::Quotient => (min, max),
                DivisionMember::Remainder => (0, 0),
            };
            assert_eq!(
                completed(run(profile, member, min, 1, &signed_64())),
                expected.0
            );
            assert_eq!(
                completed(run(profile, member, max, 1, &signed_64())),
                expected.1
            );
        }
        for outside in [min - 1, max + 1] {
            assert_eq!(
                run(profile, DivisionMember::Quotient, outside, 1, &signed_64()),
                refused(Refusal::DivisionOutOfDomain {
                    domain: crate::kernel::boxed(signed_64_interval()),
                    member: DivisionMember::Quotient,
                })
            );
            assert_eq!(
                completed(run(
                    profile,
                    DivisionMember::Remainder,
                    outside,
                    1,
                    &signed_64()
                )),
                0
            );
        }
    }
}

/// `integer_bits` 3 holds the operands `7` and `3`.
const DIV_08: ValueLimits = ValueLimits {
    integer_bits: 3,
    ..UNLIMITED
};

fn div_08(member: DivisionMember, env: &Limited) -> Outcome<Integer> {
    divide(
        &admitted(DivisionProfile::Truncating),
        member,
        &big(7),
        &big(3),
        &IntegerDomain::Mathematical,
        &env.bounds,
        &env.storage,
    )
}

#[trace("FSpec-TC-192", "FSpec-FR-147-AC-6")]
#[test]
fn div_08_exact_bound_succeeds_and_cancellation_stops_before_a_value() {
    for (member, expected) in [
        (DivisionMember::Quotient, 2),
        (DivisionMember::Remainder, 1),
    ] {
        assert_eq!(completed(div_08(member, &Limited::new(DIV_08))), expected);
        assert!(stopped_cancelled(&div_08(member, &Limited::cancelled())));
    }
}

fn mod_10(domain: &IntegerDomain, env: &Limited) -> Outcome<Integer> {
    modulo(&big(-7), &big(3), domain, &env.bounds, &env.storage)
}

#[trace("FSpec-TC-192", "FSpec-FR-147-AC-5", "FSpec-FR-147-AC-6")]
#[test]
fn div_10_mod_completes_and_stops_on_cancellation() {
    assert_eq!(
        mod_10(&IntegerDomain::Mathematical, &Limited::new(DIV_08)).completed(),
        Some(big(2))
    );
    assert!(stopped_cancelled(&mod_10(
        &IntegerDomain::Mathematical,
        &Limited::cancelled()
    )));
}

#[trace("FSpec-TC-192", "FSpec-FR-147-AC-2", "FSpec-FR-147-AC-6")]
#[test]
fn div_11_zero_divisors_are_undefined_under_the_named_limit() {
    let env = Limited::new(DIV_08);
    assert_eq!(
        divide(
            &admitted(DivisionProfile::Truncating),
            DivisionMember::Quotient,
            &big(7),
            &big(0),
            &IntegerDomain::Mathematical,
            &env.bounds,
            &env.storage
        ),
        division_by_zero()
    );
    assert_eq!(
        modulo(
            &big(7),
            &big(0),
            &IntegerDomain::Mathematical,
            &env.bounds,
            &env.storage
        ),
        division_by_zero()
    );
}

#[trace(
    "FR-495-AC-2",
    "FSpec-TC-192",
    "FSpec-FR-147-AC-5",
    "FSpec-FR-147-AC-6"
)]
#[test]
fn div_12_mod_domain_refusal_names_the_domain() {
    let unit_interval = IntegerDomain::Bounded(crate::kernel::interval(big(0), big(1)).unwrap());
    assert_eq!(
        mod_10(&unit_interval, &Limited::new(DIV_08)),
        refused(Refusal::ModuloOutOfDomain {
            domain: crate::kernel::boxed(crate::kernel::interval(big(0), big(1)).unwrap()),
        })
    );
}

#[trace("FSpec-TC-192", "FSpec-FR-147-AC-6")]
#[test]
fn div_13_an_operand_wider_than_the_integer_bit_limit_stops_the_division() {
    let outcome = div_08(
        DivisionMember::Quotient,
        &Limited::new(ValueLimits {
            integer_bits: 2,
            ..DIV_08
        }),
    );
    assert!(stopped_on_bits(&outcome, 2, 3), "{outcome:?}");
}

#[trace("FSpec-TC-192")]
#[test]
fn div_09_missing_conflicting_or_foreign_division_definitions_refuse_admission() {
    let refuse = |cause| {
        Err(PackageRefusal {
            code: PackageRefusalCode::InvalidPackage,
            cause,
        })
    };
    let floor = reference(DefinitionRole::IntegerDivisionFloor);
    assert_eq!(
        admit_integer_division(&[], None),
        refuse(PackageCause::MissingMember)
    );
    assert_eq!(
        admit_integer_division(
            &[
                floor.clone(),
                reference(DefinitionRole::IntegerDivisionEuclidean)
            ],
            None
        ),
        refuse(PackageCause::ConflictingDefinition)
    );
    // A definition is `{authority, identity}`: the catalogued identity under
    // another authority is another definition.
    let mut foreign = floor.clone();
    foreign.authority = "other".into();
    assert_eq!(
        admit_integer_division(&[foreign], None),
        refuse(PackageCause::IncompatibleDefinition)
    );
    assert_eq!(
        admit_integer_division(&[reference(DefinitionRole::Root)], None),
        refuse(PackageCause::IncompatibleDefinition)
    );
}

// ---- generated vectors -----------------------------------------------------

fn oracle(profile: DivisionProfile, a: i128, b: i128) -> (i128, i128) {
    let (q, r) = (a / b, a % b);
    match profile {
        DivisionProfile::Truncating => (q, r),
        DivisionProfile::Floor if r != 0 && (r < 0) != (b < 0) => (q - 1, r + b),
        DivisionProfile::Floor => (q, r),
        DivisionProfile::Euclidean if r < 0 && b > 0 => (q - 1, r + b),
        DivisionProfile::Euclidean if r < 0 => (q + 1, r - b),
        DivisionProfile::Euclidean => (q, r),
    }
}

#[trace(
    "FSpec-TC-192",
    "FSpec-FR-147-AC-1",
    "FSpec-FR-147-AC-2",
    "FSpec-FR-147-AC-4",
    "FSpec-FR-147-AC-5",
    "FSpec-FR-147-AC-6",
    "FSpec-FR-147-AC-9"
)]
#[test]
fn generated_members_match_the_law_oracle_domains_and_every_cancellation() {
    let bounded = IntegerDomain::Bounded(crate::kernel::interval(big(-5), big(5)).unwrap());
    let in_bounds = |value: i128| value.abs() <= 5;
    let exec = TestExec::roomy();
    let cancelled = Limited::cancelled();
    for profile in DivisionProfile::ALL {
        let selection = admitted(profile);
        for a in -20..=20 {
            for b in -20..=20 {
                let euclid = modulo(&big(a), &big(b), &bounded, exec.bounds(), exec.storage());
                if b == 0 {
                    for member in [DivisionMember::Quotient, DivisionMember::Remainder] {
                        assert_eq!(
                            run(profile, member, a, b, &IntegerDomain::Mathematical),
                            division_by_zero()
                        );
                    }
                    assert_eq!(euclid, division_by_zero());
                    continue;
                }
                let expected = oracle(profile, a, b);
                assert_law(profile, a, b, expected);
                assert_eq!(pair(profile, a, b), expected, "{profile:?} ({a},{b})");
                let euclidean = oracle(DivisionProfile::Euclidean, a, b).1;
                if euclidean.abs() <= 5 {
                    assert_eq!(euclid.completed().map(|r| int(&r)), Some(euclidean));
                } else {
                    assert!(matches!(
                        euclid,
                        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                            Refusal::ModuloOutOfDomain { .. }
                        )))
                    ));
                }

                for (member, value) in [
                    (DivisionMember::Quotient, expected.0),
                    (DivisionMember::Remainder, expected.1),
                ] {
                    let outcome = divide(
                        &selection,
                        member,
                        &big(a),
                        &big(b),
                        &bounded,
                        exec.bounds(),
                        exec.storage(),
                    );
                    if in_bounds(value) {
                        assert_eq!(
                            completed(outcome),
                            value,
                            "{profile:?} {member:?} ({a},{b})"
                        );
                    } else {
                        assert!(
                            matches!(
                                &outcome,
                                Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                                    Refusal::DivisionOutOfDomain { member: got, .. }
                                ))) if *got == member
                            ),
                            "{profile:?} {member:?} ({a},{b}): {outcome:?}"
                        );
                    }

                    assert!(stopped_cancelled(&divide(
                        &selection,
                        member,
                        &big(a),
                        &big(b),
                        &IntegerDomain::Mathematical,
                        &cancelled.bounds,
                        &cancelled.storage,
                    )));
                }
            }
        }
    }
}

/// FSpec FR-147 member-only domain: `10 div y` over `1..=10` at `y = 5`
/// evaluates to 2 although the remainder 0 is outside `1..=10`, and
/// `x rem -1` over `-10..=5` at `x = -10` evaluates to 0 although the
/// quotient 10 is outside that domain.
#[trace(
    "FR-495-AC-2",
    "FSpec-TC-192",
    "FSpec-FR-147-AC-9",
    "FSpec-FR-147-AC-10"
)]
#[test]
fn only_the_exposed_member_must_lie_in_the_consumer_domain() {
    let one_to_ten = IntegerDomain::Bounded(crate::kernel::interval(big(1), big(10)).unwrap());
    let minus_ten_to_five =
        IntegerDomain::Bounded(crate::kernel::interval(big(-10), big(5)).unwrap());
    for profile in DivisionProfile::ALL {
        assert_eq!(
            completed(run(profile, DivisionMember::Quotient, 10, 5, &one_to_ten)),
            2
        );
        assert_eq!(
            completed(run(
                profile,
                DivisionMember::Remainder,
                -10,
                -1,
                &minus_ten_to_five
            )),
            0
        );
        // The exposed member outside the domain refuses with that member as the
        // cause: quotient 10 of `-10 div -1` and remainder 0 of `10 rem 5`.
        assert_eq!(
            run(
                profile,
                DivisionMember::Quotient,
                -10,
                -1,
                &minus_ten_to_five
            ),
            refused(Refusal::DivisionOutOfDomain {
                domain: crate::kernel::boxed(crate::kernel::interval(big(-10), big(5)).unwrap()),
                member: DivisionMember::Quotient,
            })
        );
        assert_eq!(
            run(profile, DivisionMember::Remainder, 10, 5, &one_to_ten),
            refused(Refusal::DivisionOutOfDomain {
                domain: crate::kernel::boxed(crate::kernel::interval(big(1), big(10)).unwrap()),
                member: DivisionMember::Remainder,
            })
        );
    }
}
