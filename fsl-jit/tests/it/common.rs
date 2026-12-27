// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures shared by the `fsl-jit` tests.

use filament_eval::{
    CallFailure, Evaluation, FamilyOutcome, StopAtStep, StopRecord, StorageLimits,
};
use filament_exact::{
    admit_text, form, planned_equality, Bounds, Cancel, CollectionType, Decimal, Integer,
    IntegerInterval, Outcome, Rational, Stop, StorageBudget, StorageClass, Text, TextPayload,
    TextProfile, TextType, Value, ValueLimits,
};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use fsl_eval::context::{EvalContext, StorageSettings};
use fsl_eval::execution::{
    EntrySelection, ExecutionBackend, PrepareLimits, PreparedCall, PreparedEntries,
};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_eval::value::S6aRewardEvaluator;
use fsl_foundation::QualifiedName;
use fsl_jit::{Jit, PreparedJit};
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use std::sync::LazyLock;

/// Value limits wide enough that no fixture meets one: every comparison that
/// is not about a limit runs under these.
pub const ROOMY: ValueLimits = ValueLimits {
    integer_bits: 1 << 16,
    decimal_digits: 1 << 16,
    scale_expansion: 1 << 16,
    text_input_bytes: 1 << 20,
    text_scalars: 1 << 20,
    normalized_scalars: 1 << 20,
    unit_edges: 1 << 20,
    value_occurrences: 1 << 20,
};

/// `declarations` compiled as one complete-V1 unit into a checked package.
pub fn package_of(declarations: &str) -> CheckedPackage {
    package_with_mode(declarations, CheckMode::Linked)
}

pub fn package_with_mode(declarations: &str, mode: CheckMode) -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n{declarations}"
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default()
            .with_tokens(1 << 24)
            .with_nodes(1 << 24)
            .with_source_bytes(1 << 26)
            .with_steps(1 << 40),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &FIXTURES.bounds,
        &FIXTURES.storage,
    )
    .expect("the unit assembles");
    CheckedPackage::link(
        declarations
            .check(
                mode,
                CheckingLimits::default()
                    .with_nodes(1 << 30)
                    .with_input_bytes(1 << 30),
                &S6aRewardEvaluator,
            )
            .expect("the unit checks"),
    )
}

pub fn name(function: &str) -> QualifiedName {
    QualifiedName::unqualified(function, &FIXTURES.bounds, &FIXTURES.storage)
        .expect("an identifier")
}

pub fn int(value: i64) -> Value {
    Value::Integer(Integer::from(value))
}

pub fn select(functions: &[&str]) -> Vec<EntrySelection> {
    functions
        .iter()
        .map(|function| EntrySelection::function(name(function)))
        .collect()
}

pub fn prepare<'p>(package: &'p CheckedPackage, functions: &[&str]) -> PreparedJit<'p> {
    Jit.prepare(
        package,
        &select(functions),
        &PrepareLimits::default(),
        &Cancel::new(),
    )
    .unwrap_or_else(|failure| panic!("the JIT prepares: {failure:?}"))
}

/// Bounds over `limits` with a fresh, untripped cancellation handle.
pub fn bounds(limits: ValueLimits) -> Bounds {
    Bounds::new(limits, Cancel::new())
}

/// Run with a counted native token, optionally releasing a deadline on a poll.
pub fn with_native_deadline<R>(
    limits: ValueLimits,
    at: Option<usize>,
    run: impl FnOnce(&Bounds) -> R,
) -> (R, usize) {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, OnceLock};

    let handle = Arc::new(OnceLock::<Cancel>::new());
    let polls = Arc::new(AtomicUsize::new(0));
    let observed = Arc::downgrade(&handle);
    let counted = Arc::clone(&polls);
    let cancel = Cancel::observing(move || {
        let current = counted.fetch_add(1, Ordering::SeqCst) + 1;
        if at == Some(current) {
            observed
                .upgrade()
                .unwrap()
                .get()
                .unwrap()
                .cancel(filament_exact::CancelCause::Deadline);
        }
    });
    assert!(handle.set(cancel.clone()).is_ok());
    let result = run(&Bounds::new(limits, cancel));
    (result, polls.load(Ordering::SeqCst))
}

/// The `storage.*` settings a storage stop of the test route names.
const SETTINGS: StorageSettings = StorageSettings {
    builder: "storage.builder_bytes",
    pending: "storage.session_bytes",
};

/// The byte bound of each of the test route's storage owners.
const STORAGE_BYTES: u64 = 1 << 31;

/// Run `body` over a route-root context under `bounds`, stopping before
/// dispatch `stop_at` when one is named.
pub fn with_ctx<R>(
    bounds: &Bounds,
    stop_at: Option<StopAtStep>,
    body: impl FnOnce(&mut EvalContext<'_>) -> R,
) -> R {
    let mut ctx = EvalContext::route_root(
        bounds,
        StorageLimits {
            pending_bytes: STORAGE_BYTES,
            builder_bytes: STORAGE_BYTES,
        },
        SETTINGS,
    );
    if let Some(stop_at) = stop_at {
        ctx = ctx.stopping_at(stop_at);
    }
    body(&mut ctx)
}

/// A supplied-value run over `bounds`, sharing its cancellation handle.
pub fn supplied_run(bounds: &Bounds) -> SuppliedRun {
    SuppliedRun::new(
        SuppliedLimits::default(),
        bounds.clone(),
        StorageBudget::new(StorageClass::Builder, STORAGE_BYTES),
    )
    .expect("a run")
}

/// Owned copies of `arguments`: a `Value` is not `Clone`, and a call takes
/// its arguments by value.
pub fn copied(arguments: &[Value]) -> Vec<Value> {
    arguments
        .iter()
        .map(|argument| {
            argument
                .checked_copy(&FIXTURES.bounds, &FIXTURES.storage)
                .expect("an argument copies")
        })
        .collect()
}

/// One call's outcome, rendered (an `Evaluation` has no equality): its
/// verdict or stop, location, losses and live-occurrence peak, or its
/// failure. The stop record's step count and frames are diagnostic and read
/// separately.
pub struct Run {
    pub result: Rendered,
    pub stop: Option<Box<StopRecord>>,
    /// The call stopped at a cancellation (a cancel or a stop-at-step), which
    /// is never a verdict.
    pub cancelled: bool,
}

/// A call's rendered result and its completed value, if any. `Value`'s own
/// `Debug` names only the kind, so equality compares the values themselves
/// with the kernel's exact equality.
pub struct Rendered {
    text: String,
    value: Option<Value>,
}

impl Rendered {
    /// The verdict or failure without the live-occurrence peak.
    pub fn verdict(&self) -> &str {
        self.text
            .split_once(" peak ")
            .map_or(&self.text, |(verdict, _)| verdict)
    }

    /// Whether the rendered text names `needle`.
    pub fn contains(&self, needle: &str) -> bool {
        self.text.contains(needle)
    }
}

impl PartialEq for Rendered {
    fn eq(&self, other: &Self) -> bool {
        self.text == other.text
            && match (&self.value, &other.value) {
                (None, None) => true,
                (Some(left), Some(right)) => same_value(left, right),
                _ => false,
            }
    }
}

impl std::fmt::Debug for Rendered {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.text)
    }
}

impl std::fmt::Display for Rendered {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.text)
    }
}

/// Whether two values are exactly equal under the kernel's equality; a value
/// of another kind, or an equality that stops, is not.
pub fn same_value(left: &Value, right: &Value) -> bool {
    matches!(
        planned_equality(left, right, &FIXTURES.bounds, &FIXTURES.storage),
        Outcome::Completed(true)
    )
}

/// An outcome rendered with Boolean and Integer completions spelled out.
fn outcome_text(outcome: &FamilyOutcome<Value>) -> String {
    match outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => {
            format!("Completed({})", value_text(value))
        }
        other => format!("{other:?}"),
    }
}

pub fn value_text(value: &Value) -> String {
    match value {
        Value::Boolean(flag) => format!("Boolean({flag})"),
        Value::Integer(integer) => {
            let spelled = integer
                .to_decimal_text(&FIXTURES.bounds, &FIXTURES.storage)
                .expect("an integer spells");
            format!("Integer({})", spelled.as_str())
        }
        other => format!("{other:?}"),
    }
}

pub fn rendered(result: Result<Evaluation, CallFailure>) -> Run {
    match result {
        Ok(evaluation) => {
            let text = format!(
                "{} at {:?} losses {:?} peak {}",
                outcome_text(&evaluation.outcome),
                evaluation.location,
                evaluation.losses,
                evaluation.peak_live_occurrences
            );
            let cancelled = matches!(
                evaluation.outcome,
                FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Cancelled { .. }))
            );
            let value = match evaluation.outcome {
                FamilyOutcome::Evaluated(Outcome::Completed(value)) => Some(value),
                _ => None,
            };
            Run {
                result: Rendered { text, value },
                cancelled,
                stop: evaluation.stop,
            }
        }
        Err(failure) => Run {
            result: Rendered {
                text: format!("{failure:?}"),
                value: None,
            },
            stop: None,
            cancelled: matches!(failure, CallFailure::Cancelled(_)),
        },
    }
}

pub fn interpreted(
    package: &CheckedPackage,
    function: &str,
    arguments: &[Value],
    limits: ValueLimits,
) -> Run {
    interpreted_stopping(package, function, arguments, limits, None)
}

/// `interpreted` stopping before dispatch `stop_at`.
pub fn interpreted_stopping(
    package: &CheckedPackage,
    function: &str,
    arguments: &[Value],
    limits: ValueLimits,
    stop_at: Option<StopAtStep>,
) -> Run {
    rendered(interpreted_over(
        package,
        function,
        arguments,
        &bounds(limits),
        stop_at,
    ))
}

/// One interpreter call of `function` under `bounds`, whose handle the call polls.
pub fn interpreted_over(
    package: &CheckedPackage,
    function: &str,
    arguments: &[Value],
    bounds: &Bounds,
    stop_at: Option<StopAtStep>,
) -> Result<Evaluation, CallFailure> {
    let mut run = supplied_run(bounds);
    with_ctx(bounds, stop_at, |ctx| {
        package.call_supplied(
            &name(function),
            copied(arguments),
            &ObjectEnvironment::default(),
            ctx,
            &mut run,
        )
    })
}

pub fn jitted(
    prepared: &PreparedJit<'_>,
    package: &CheckedPackage,
    function: &str,
    arguments: &[Value],
    limits: ValueLimits,
) -> Run {
    jitted_with_session(
        prepared,
        package,
        function,
        arguments,
        limits,
        filament_eval::SessionLimits::default(),
    )
}

/// `jitted` under the caller's own session limits.
pub fn jitted_with_session(
    prepared: &PreparedJit<'_>,
    package: &CheckedPackage,
    function: &str,
    arguments: &[Value],
    limits: ValueLimits,
    session: filament_eval::SessionLimits,
) -> Run {
    jitted_stopping(
        prepared, package, function, arguments, limits, session, None,
    )
}

/// `jitted` stopping before dispatch `stop_at`.
pub fn jitted_stopping(
    prepared: &PreparedJit<'_>,
    _package: &CheckedPackage,
    function: &str,
    arguments: &[Value],
    limits: ValueLimits,
    session: filament_eval::SessionLimits,
    stop_at: Option<StopAtStep>,
) -> Run {
    let bounds = bounds(limits);
    rendered(jitted_over(
        prepared, function, arguments, &bounds, session, stop_at,
    ))
}

/// One JIT call of `function` under `bounds`, whose handle the call polls.
pub fn jitted_over(
    prepared: &PreparedJit<'_>,
    function: &str,
    arguments: &[Value],
    bounds: &Bounds,
    session: filament_eval::SessionLimits,
    stop_at: Option<StopAtStep>,
) -> Result<Evaluation, CallFailure> {
    let mut run = supplied_run(bounds);
    let arguments = copied(arguments);
    with_ctx(bounds, stop_at, |ctx| {
        prepared.call(PreparedCall {
            entry: &name(function),
            arguments: &arguments,
            environment: &ObjectEnvironment::default(),
            limits: &fsl_eval::execution::CallLimits { session },
            ctx,
            run: &mut run,
            cancel: bounds.cancel(),
        })
    })
}

/// The trait object's `unsupported` list, for assertions.
pub fn unsupported_names(prepared: &impl PreparedEntries) -> Vec<String> {
    prepared
        .unsupported()
        .iter()
        .map(|(selection, _)| {
            selection.name().map_or_else(
                || "<expression>".to_owned(),
                |name| name.render_double_colon(),
            )
        })
        .collect()
}

/// `call` through the seam trait under `ROOMY` limits.
pub fn jitted_call(
    prepared: &PreparedJit<'_>,
    _package: &CheckedPackage,
    function: &str,
    arguments: &[Value],
) -> Result<Evaluation, CallFailure> {
    jitted_over(
        prepared,
        function,
        arguments,
        &bounds(ROOMY),
        filament_eval::SessionLimits::default(),
        None,
    )
}

/// The bounds and workspace fixtures admit their argument values under: wide
/// enough that admission never refuses them, never cancelled.
struct Fixtures {
    bounds: Bounds,
    storage: StorageBudget,
}

static FIXTURES: LazyLock<Fixtures> = LazyLock::new(|| Fixtures {
    bounds: Bounds::new(ROOMY, Cancel::new()),
    storage: StorageBudget::new(StorageClass::Workspace, STORAGE_BYTES),
});

/// `bytes` as an admitted NFC text of at most 8 scalars.
pub fn admitted_text(bytes: &[u8]) -> Outcome<Text> {
    let payload = TextPayload::construct(
        std::str::from_utf8(bytes).expect("UTF-8 fixture text"),
        None,
        &FIXTURES.bounds,
        &FIXTURES.storage,
    )
    .expect("text payload");
    admit_text(
        &payload,
        &TextType::new(0, 8, TextProfile::Nfc).expect("text type"),
        &FIXTURES.bounds,
        &FIXTURES.storage,
    )
}

/// `elements` formed into a value of `collection_type`.
pub fn admitted_form(collection_type: &CollectionType, elements: Vec<Value>) -> Outcome<Value> {
    form(
        collection_type,
        elements,
        &FIXTURES.bounds,
        &FIXTURES.storage,
    )
}

/// The integer spelled `spelling`, any value that fits 128 bits: wider than a
/// machine word, which is what the wide-argument fixtures need.
pub fn wide(spelling: &str) -> Integer {
    Integer::from(
        spelling
            .parse::<i128>()
            .expect("a 128-bit integer spelling"),
    )
}

/// The wide bounds fixtures are built and admitted under.
pub fn fixture_bounds() -> &'static Bounds {
    &FIXTURES.bounds
}

/// The workspace budget fixtures are built and admitted under.
pub fn fixture_storage() -> &'static StorageBudget {
    &FIXTURES.storage
}

/// The reduced rational `numerator / denominator`.
pub fn rational(numerator: i64, denominator: i64) -> Rational {
    Rational::from_parts(
        &Integer::from(numerator),
        &Integer::from(denominator),
        &FIXTURES.bounds,
        &FIXTURES.storage,
    )
    .expect("a rational")
}

/// The decimal `coefficient × 10^-scale`.
pub fn decimal(coefficient: i64, scale: u32) -> Decimal {
    Decimal::from_coefficient(
        Integer::from(coefficient),
        scale,
        &FIXTURES.bounds,
        &FIXTURES.storage,
    )
    .expect("a decimal")
}

/// Whether two decimals have the same normalized representation, which is
/// their numerical equality.
pub fn same_decimal(left: &Decimal, right: &Decimal) -> bool {
    left.normalized() == right.normalized()
}

/// A copy of `text` (a `Text` is not `Clone`).
pub fn copy_text(text: &Text) -> Text {
    text.checked_copy(&FIXTURES.bounds, &FIXTURES.storage)
        .expect("the text copies")
}

/// The integer interval `[lower, upper]`.
pub fn interval(lower: i64, upper: i64) -> IntegerInterval {
    IntegerInterval::construct(
        Integer::from(lower),
        Integer::from(upper),
        &FIXTURES.bounds,
        &FIXTURES.storage,
    )
    .expect("a non-empty interval")
}
