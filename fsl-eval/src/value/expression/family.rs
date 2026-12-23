// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL#214 (FR-065): the S6a/evaluation half of `Value`'s
//! function-declaration and function-application checked-family glue.
//!
//! This module holds [`ValueFunctionFamily`]'s
//! [`super::s6a::ReferenceEvaluation`] half. The checked-package producer
//! FR-065-AC-2 verifies against is `fsl_package::emit` plus its I2
//! reader (`fsl-package-write/src/emit/tests.rs`); S4 linking is
//! `fsl_package_base::CheckedPackage::link`, not a step this module repeats.
//! ADR-011 §7.3 M-5 (FR-068) moved this module's checking-only
//! half -- identity minting, [`fsl_semantics::check::PackageDeclarations::check`]'s
//! own [`fsl_semantics::family::FamilyContract`] hook, and the `OccurrenceMap`
//! `check` builds from it -- into `check::family`, since FR-068-
//! AC-3 forbids `check` importing anything from `value::expression`; see
//! that module's own doc for why the split runs through `family.rs` even
//! though FR-068 itself only names seven of `value::expression`'s eight
//! submodules. `ValueFunctionFamily` is re-exported from there
//! ([`fsl_semantics::check::ValueFunctionFamily`]) and this module implements its
//! evaluation half over it -- layer 5 depending on layer 3 is the
//! permitted direction (ADR-011 §6.1).

use filament_eval::{LiveContext, SessionLimits};
use filament_exact::{NodeKey, Value};
use filament_semantic_value::catalog::InternalFault;

use crate::context::EvalContext;
use fsl_semantics::check::ValueFunctionFamily;

/// Seals [`super::CheckedPackageEvaluation`]: [`super::CheckedPackage`] and
/// the bytes-only `BarePackage` (FR-531) are its implementors, and an implementation for any other type would have
/// no meaning. Declared here because `value::expression`'s own `mod.rs`
/// declares only `evaluate` and `family` (TC-170).
pub(super) mod sealed {
    /// The private supertrait of [`super::super::CheckedPackageEvaluation`].
    pub trait Sealed {}
    impl Sealed for super::super::CheckedPackage {}
    impl Sealed for fsl_package_read::BarePackage<'_> {}
}

/// `ValueFunctionFamily`'s real evaluation environment (ADR-012 §2's
/// `evaluate` hook, FR-062-AC-1/AC-6): the checked package `checked`'s
/// identity resolves against and the caller's object environment -- both
/// borrowed for the one call, never owned by the family marker type. The
/// execution context is not part of it: the hook's own `ctx` parameter
/// carries the bounds and storage of the whole call.
/// [`super::CheckedPackageEvaluation::call`] is this environment's one real
/// (non-test) constructor.
pub(crate) struct EvaluationEnv<'a> {
    pub(crate) package: &'a super::CheckedPackage,
    pub(crate) objects: &'a fsl_semantics::model::object_environment::ObjectEnvironment,
    pub(crate) arguments: Option<Vec<Value>>,
    /// The last hook call's `Evaluation.location` (FR-090-OQ-3 ruling): the
    /// hook's `EvalOutcome` holds no location, so the hook records it here
    /// on every `Ok` return and [`super::CheckedPackage::call`] reads it.
    pub(crate) location: Option<filament_semantic_value::location::ExpressionLocation>,
    /// The last hook call's `Evaluation.losses`, recorded like `location`.
    pub(crate) losses: Vec<filament_semantic_value::loss::LocatedLoss>,
    /// The last hook call's stop record, recorded alongside its location.
    pub(crate) stop: Option<Box<filament_exact::StopRecord>>,
    /// The last hook call's peak live-occurrence count.
    pub(crate) peak_live_occurrences: u64,
    /// The evaluator session bound mirrored by the S6a machine.
    pub(crate) session_limits: SessionLimits,
    /// A transition count inherited from the checked-closure scheduler.
    pub(crate) live_context: Option<LiveContext>,
}

impl<'a> EvaluationEnv<'a> {
    /// A fresh environment holding `arguments`, with no location and no
    /// losses recorded.
    pub(crate) fn new(
        package: &'a super::CheckedPackage,
        objects: &'a fsl_semantics::model::object_environment::ObjectEnvironment,
        arguments: Vec<Value>,
    ) -> Self {
        Self {
            package,
            objects,
            arguments: Some(arguments),
            location: None,
            losses: Vec::new(),
            stop: None,
            peak_live_occurrences: 0,
            session_limits: SessionLimits::default(),
            live_context: None,
        }
    }

    /// An environment for a scheduler-driven call with an explicit
    /// live-occurrence bound.
    pub(crate) fn with_session_limits(
        package: &'a super::CheckedPackage,
        objects: &'a fsl_semantics::model::object_environment::ObjectEnvironment,
        arguments: Vec<Value>,
        session_limits: SessionLimits,
    ) -> Self {
        Self {
            session_limits,
            ..Self::new(package, objects, arguments)
        }
    }

    /// An environment for a scheduler-driven call sharing its transition's
    /// live-occurrence count with the synchronous FSL machine.
    pub(crate) fn with_live_context(
        package: &'a super::CheckedPackage,
        objects: &'a fsl_semantics::model::object_environment::ObjectEnvironment,
        arguments: Vec<Value>,
        session_limits: SessionLimits,
        live_context: LiveContext,
    ) -> Self {
        Self {
            live_context: Some(live_context),
            ..Self::with_session_limits(package, objects, arguments, session_limits)
        }
    }
}

impl super::s6a::ReferenceEvaluation for ValueFunctionFamily {
    type Observed = Value;
    type Env<'a> = EvaluationEnv<'a>;
    type Key = NodeKey;

    /// Reads only `checked` (a bare identity) and `env`'s
    /// checked package/object environment. `env.package` is a
    /// `&CheckedPackage`, which exposes string-shaped accessors this hook
    /// does not call; that is held by tests, not the type
    /// (FR-062-AC-6's second sentence: `tests/it/evaluate_reads_no_display_strings.rs`
    /// scans this hook and the evaluator for rendering and those accessors,
    /// and `fsl-eval/tests/it/evaluation_ignores_display_strings.rs` renames
    /// every declared name).
    /// `ctx` (the execution context every family's `evaluate` takes) carries
    /// the bounds and storage of the whole call: the body runs against it, so
    /// every nested call and value operation is bounded by the one context
    /// the caller built. The hook admits no call of its own; the scheduler
    /// that delivers an application has already admitted it.
    ///
    /// **`location`, `losses` and `stop` are recorded in `env` (FR-090-OQ-3
    /// ruling).** The hook's `EvalOutcome` holds none of them (ADR-012 §2).
    /// The hook resets them at entry and writes them on every `Ok` return. A
    /// consumed `env` faults before the body runs, so a reused env never
    /// reports an earlier call's location, losses or stop record.
    ///
    /// FR-063-AC-7: `#[deny(...)]` closes the `_ => unsupported(...)` escape
    /// hatch this function's own `FamilyOutcome` match -- the seam probe's
    /// evidence for "the one match over `filament_eval::FamilyOutcome`"
    /// (`checked_in_locations`'s own doc) -- would otherwise let slip past
    /// unnoticed by the probe alone.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn evaluate<'a>(
        checked: &NodeKey,
        env: &mut EvaluationEnv<'a>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<filament_eval::EvalOutcome<Value>, InternalFault> {
        env.location = None;
        env.losses.clear();
        env.stop = None;
        env.peak_live_occurrences = 0;
        // FR-090-AC-3 (ADR-013 T-4): `call` always resolves `checked` from
        // this same package's declarations before calling `evaluate`, so a
        // lookup miss here means the two lookups disagreed -- a broken S6a
        // invariant, never a caller-input refusal (`call` supplied nothing
        // wrong). `call` forwards it as `CallFailure::Fault`.
        let function = env
            .package
            .checked()
            .functions()
            .function_by_identity(checked)
            .ok_or_else(|| InternalFault::new("S6a", "checked-identity-not-resolved-by-package"))?;
        // A second `evaluate` call on the same `env` finds its arguments
        // already taken: a broken S6a invariant (FR-090-AC-3), with its own
        // identifier, never a silent zero-argument evaluation. A consumed env
        // always faults.
        // `CheckedPackage::call` builds a fresh env per call, so this is
        // unreached through it.
        let Some(arguments) = env.arguments.take() else {
            return Err(InternalFault::new(
                "S6a",
                "evaluation-environment-arguments-already-consumed",
            ));
        };
        let mut machine = super::evaluate::Machine::new(
            env.package.checked().scope(),
            env.package.checked(),
            Some(env.package.clock_declaration_table()),
            env.objects,
            ctx,
            env.package.checked().dispatch_tables(),
        )
        .with_session_limits(env.session_limits)
        .with_formed_units(function.formed_units());
        if let Some(context) = env.live_context.as_ref() {
            machine = machine.with_live_context(context.clone());
        }
        let evaluation = machine.run_call(function.body(), function.slots(), arguments)?;
        env.location = evaluation.location;
        env.losses = evaluation.losses;
        env.stop = evaluation.stop;
        env.peak_live_occurrences = evaluation.peak_live_occurrences;
        match evaluation.outcome {
            filament_eval::FamilyOutcome::Evaluated(outcome) => {
                Ok(filament_eval::EvalOutcome::Kernel(outcome))
            }
            filament_eval::FamilyOutcome::Stopped(record) => {
                Ok(filament_eval::EvalOutcome::Stopped(record))
            }
            filament_eval::FamilyOutcome::FamilyEvaluated(result) => {
                Ok(filament_eval::EvalOutcome::Family(result))
            }
            // FR-063: no arm for the probe variant under `--cfg seam_probe`
            // alone (`E0004`, this seam's evidence).
            //
            // The arm below exists only in the probe's build of the crates
            // above `fsl-eval` (`--cfg seam_probe_eval_downstream`):
            // `fsl-replay` depends on this crate, so it must compile there
            // for the root crate's own seams to be reached at all.
            #[cfg(seam_probe_eval_downstream)]
            filament_eval::FamilyOutcome::__SeamProbe => {
                unreachable!("never constructed outside the probe build")
            }
        }
    }
}

// FR-062-AC-8/FR-063-AC-6 (ADR-012 §5.1 S4, "each family Cause enum's
// catalog_code()" seam-probe coverage) is real now, not deferred.
// `Value`'s function-declaration family has a real `Cause`:
// `ValueFunctionFamily::Cause = fsl_semantics::check::SemanticCheckRefusal`
// (`fsl_semantics::check::family`), returned through
// `fsl_foundation::diagnostic::StageFailure::Refused` when `check` genuinely refuses
// (an ill-typed or undefined body). `SemanticCheckRefusal`'s own `catalog_code()`
// mapping (`CheckCause::code`/`CheckCause::cause`, `src/check/refusal.rs`)
// already existed and was exhaustive by construction -- it is `Value`'s
// pre-existing checking-refusal vocabulary, not a new enum authored to fill
// this associated type. FR-063's S4 seam probe is wired onto it:
// `CheckCause::code` (`fsl-semantics-check/src/check/refusal.rs`) carries a
// `#[cfg(seam_probe)]` variant with no arm, the same shape
// `FamilyKind::catalog_code_prefix`'s S1 probe already used, and
// `xtask::seam_probe::checked_in_locations` checks it in as this
// repository's one S4 location (FR-062-AC-8, TC-161); `CheckCause::cause`
// carries the probe variant's arm instead. Doing the same for whichever of
// the other five families migrates a real `Cause` next remains open work,
// but S4 itself is no longer unimplemented.
//
// An earlier version of this file instead kept an uninhabited
// `DeclarationCause` with a `#[cfg(seam_probe)]` probe variant, on the
// theory that the probe build would demonstrate S4 the same way it
// demonstrates S1 (`FamilyKind`). It did not: `FamilyKind`'s probe works
// because six real variants and real production `match`es already exist, so
// adding a seventh variant breaks matches nothing else could reach
// otherwise -- a real author has to notice. `DeclarationCause` had no real
// variant and no production `match` beside its own `catalog_code()`; the
// only thing that could ever fail under the probe was that same function
// gaining one more arm. That was the construct testing itself, not a seam,
// which is why it was deleted rather than reused now that a real cause
// exists.

#[cfg(test)]
mod family_contract_tests {
    use super::super::s6a::ReferenceEvaluation;
    use super::*;
    use crate::context::StorageSettings;
    use crate::test_support::{context, value_limits};
    use filament_eval::EvalOutcome;
    use filament_eval::StorageLimits;
    use filament_exact::{Bounds, Cancel, Outcome, SemanticStop, Stop};
    use filament_semantic_value::checking::CheckMode;
    use filament_semantic_value::checking::CheckingLimits;
    use fsl_forms::{Expression, FunctionDeclaration, TypeForm};
    use fsl_semantics::check::test_support::{
        check_context, declaration_signature, declarations_for, limits, Signatures, TestExec,
    };
    use fsl_semantics::check::{
        declaration, empty_scope, fixture_source, root_location, PackageDeclarations,
    };
    use fsl_semantics::family::{
        test_support::DiagnosticSink, test_support::ScopeStack, FamilyContract,
    };
    use fsl_semantics::model::object_environment::ObjectEnvironment;
    use ix_trace_rs::trace;

    /// A route context over `bounds` with generous storage.
    fn route(bounds: &Bounds) -> EvalContext<'_> {
        EvalContext::route_root(
            bounds,
            StorageLimits {
                pending_bytes: 1 << 20,
                builder_bytes: 1 << 20,
            },
            StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.pending_bytes",
            },
        )
    }

    /// `Value`'s function-declaration family is a real `FamilyContract`
    /// implementation, reachable through the trait, not a free-standing
    /// function with no shared associated-type binding, and its checked
    /// identity is FR-092 vector F1. Untagged for FR-062-AC-1 (PR #262
    /// review, finding F3): AC-1 requires all six contract parts as
    /// compile-time obligations, and this trait now has only `check` -- see
    /// FR-062's own amended Acceptance Criteria for why AC-1 is recorded
    /// unbacked rather than retagged onto a narrower claim.
    #[trace("TC-380", "FR-065-AC-7")]
    #[test]
    fn value_function_family_checks_through_the_contract() {
        let scope = empty_scope();
        let location = root_location();
        let own_signature = declaration_signature("f");
        let signatures = Signatures::default();
        let declarations = declarations_for(
            &scope,
            &signatures,
            &own_signature,
            &[],
            CheckingLimits::default(),
            &location,
        );
        let mut exec = TestExec::roomy();
        let mut diagnostics = DiagnosticSink::default();
        let mut scopes = ScopeStack::default();
        let mut cx = check_context(
            &declarations,
            limits(),
            &mut exec,
            &mut diagnostics,
            &mut scopes,
        );
        let form = declaration("f", Expression::boolean(true));
        ValueFunctionFamily::check(&form, &mut cx).unwrap();
        assert_eq!(diagnostics.entries_len(), 1);
        // The admitted declaration is declared once and has an identity.
        {
            let mut declarations = PackageDeclarations::new(
                fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.functions = vec![form];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("f checks")
        .function_identity("f")
        .expect("f is declared");
    }

    /// TC-160 (FR-062-AC-4): a function declaration whose body holds no
    /// scalar operation application carries no claim, so `requirements` on
    /// its checked node is empty, and a second call on the same node is
    /// equal.
    #[trace("TC-160", "FR-062-AC-4")]
    #[test]
    fn a_function_declaration_has_no_requirements() {
        let scope = empty_scope();
        let location = root_location();
        let own_signature = declaration_signature("f");
        let signatures = Signatures::default();
        let declarations = declarations_for(
            &scope,
            &signatures,
            &own_signature,
            &[],
            CheckingLimits::default(),
            &location,
        );
        let mut exec = TestExec::roomy();
        let mut diagnostics = DiagnosticSink::default();
        let mut scopes = ScopeStack::default();
        let mut cx = check_context(
            &declarations,
            limits(),
            &mut exec,
            &mut diagnostics,
            &mut scopes,
        );
        let form = declaration("f", Expression::boolean(true));
        let checked = ValueFunctionFamily::check(&form, &mut cx)
            .expect("f checks")
            .into_value();
        assert!(ValueFunctionFamily::requirements(&checked).is_empty());
        assert_eq!(
            ValueFunctionFamily::requirements(&checked),
            ValueFunctionFamily::requirements(&checked)
        );
    }

    /// PR #262 review, finding F17 (round 3, item 8), amended by FR-090-AC-3
    /// (TC-384): a second `evaluate` call on the same `EvaluationEnv` --
    /// whose `arguments` the first call already consumed via `.take()` --
    /// is a broken S6a invariant, `Err(InternalFault)` naming stage `"S6a"`,
    /// never a silent zero-argument evaluation and never a
    /// `FamilyResult`/kernel-shaped refusal. `EvaluationEnv`'s one real
    /// (non-test) constructor (`CheckedPackage::call`) never reaches this:
    /// it always builds a fresh env with `Some(arguments)` and calls
    /// `evaluate` exactly once, so the guard is unreached through that
    /// path. This test bypasses that constructor -- the same thing the F17
    /// finding's own fix verified by hand and then reverted, leaving the
    /// fix itself unguarded -- and lands the guard with a real second call,
    /// asserting the S6a seam's own result directly rather than through
    /// `CheckedPackage::call`'s own match arm.
    #[trace("FR-090-AC-3", "TC-384")]
    #[test]
    fn evaluate_faults_on_a_second_call_on_the_same_env() {
        let graph = {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.functions = vec![declaration("f", Expression::boolean(true))];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("one boolean-literal function checks cleanly");
        let identity = graph
            .function_identity("f")
            .expect("f is declared in this package");
        // ADR-013 T-1 (FR-087): the S4 link step, over an
        // empty dependency closure -- this fixture declares no import.
        let package = fsl_package_base::CheckedPackage::link(graph);
        let objects = ObjectEnvironment::default();
        let mut env = EvaluationEnv::new(&package, &objects, Vec::new());
        let bounds = Bounds::new(value_limits(), Cancel::new());
        let mut ctx = route(&bounds);
        ValueFunctionFamily::evaluate(&identity, &mut env, &mut ctx)
            .expect("first call, with real arguments still present, evaluates cleanly");
        let fault = ValueFunctionFamily::evaluate(&identity, &mut env, &mut ctx)
            .expect_err("second call on the same env, arguments already consumed, must fault");
        assert_eq!(fault.stage(), "S6a");
        assert_eq!(
            fault.category(),
            filament_semantic_value::catalog::Category::InternalFailure
        );
        assert_eq!(
            fault.invariant(),
            "evaluation-environment-arguments-already-consumed"
        );
    }

    /// `name(p: Decimal[1..10000; 2, 2; mode]): Decimal[1..10000; 2, 2; mode]
    /// = p / decimal(3, 0)`. With `nearest-even` a call on 1 completes and
    /// records one loss; with `exact` it stops with a refusal, located at the
    /// division.
    fn decimal_division(name: &str, mode: &str) -> FunctionDeclaration {
        let decimal = |bounds: [&str; 5]| {
            TypeForm::builtin(
                fsl_forms::BuiltinType::Decimal,
                fsl_foundation::Span { start: 0, end: 0 },
            )
            .with_bounds(bounds.map(str::to_owned).to_vec())
        };
        let profile = decimal(["1", "10000", "2", "2", mode]);
        FunctionDeclaration::new(
            name,
            vec![("p".to_owned(), profile.clone())],
            profile,
            None,
            // A nonzero `decimal(c, s)` literal is the only decimal divisor
            // that discharges the nonzero obligation (FR-093 "Decimal
            // constructors").
            Expression::binary(
                fsl_forms::BinaryOperator::Divide,
                Expression::name("p".to_owned()),
                Expression::decimal(
                    fsl_forms::IntegerLiteral::parse("3").expect("an integer literal"),
                    0,
                ),
            ),
        )
    }

    /// FR-090: the hook records `location`, `losses` and `stop` on every `Ok`
    /// return, so a reused env never reports an earlier call's location,
    /// losses or stop record. On one env: an exact division of 3 completes
    /// with no location, no loss and no stop record; an exact division of 1
    /// stops with a refusal, a location and a stop record; a third call, with
    /// its arguments consumed, faults before the body runs.
    #[test]
    fn a_reused_env_never_reports_an_earlier_calls_location() {
        let graph = {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.functions = vec![decimal_division("exact", "exact")];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("p / decimal(3, 0) checks cleanly");
        let exact = graph
            .function_identity("exact")
            .expect("exact is declared in this package");
        let package = fsl_package_base::CheckedPackage::link(graph);
        let objects = ObjectEnvironment::default();
        let (bounds, storage) = context();
        let decimal = |coefficient: i64| {
            Value::Decimal(
                filament_exact::Decimal::from_coefficient(
                    filament_exact::Integer::from(coefficient),
                    0,
                    &bounds,
                    &storage,
                )
                .expect("a small decimal"),
            )
        };
        let mut env = EvaluationEnv::new(&package, &objects, vec![decimal(3)]);
        let mut ctx = route(&bounds);

        let first = ValueFunctionFamily::evaluate(&exact, &mut env, &mut ctx)
            .expect("the exact division of 3 completes");
        assert!(
            matches!(first, EvalOutcome::Kernel(Outcome::Completed(_))),
            "{first:?}"
        );
        assert_eq!(env.location, None);
        assert!(env.losses.is_empty(), "{:?}", env.losses);
        assert!(env.stop.is_none(), "a completed call records no stop");

        env.arguments = Some(vec![decimal(1)]);
        let second = ValueFunctionFamily::evaluate(&exact, &mut env, &mut ctx)
            .expect("the exact division of 1 stops in Ok");
        assert!(
            matches!(
                second,
                EvalOutcome::Kernel(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(_))))
            ),
            "{second:?}"
        );
        assert!(env.location.is_some(), "a refusal is located");
        assert!(
            env.stop.is_some(),
            "a stopped call records where it stopped"
        );
        assert!(env.losses.is_empty(), "{:?}", env.losses);

        env.arguments = None;
        let fault = ValueFunctionFamily::evaluate(&exact, &mut env, &mut ctx)
            .expect_err("a consumed env faults before the body runs");
        assert_eq!(
            fault.invariant(),
            "evaluation-environment-arguments-already-consumed"
        );
        assert_eq!(env.location, None, "a faulted call reports no location");
        assert!(env.stop.is_none(), "a faulted call reports no stop record");
    }
}
