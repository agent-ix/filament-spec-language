// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures shared by the `fsl-jit` tests.

use filament_eval::origins::CheckedOriginMaps;
use filament_eval::{
    CallFailure, Evaluation, Exec, FamilyOutcome, StopAtStep, StopRecord, StorageLimits,
};
use filament_exact::{
    admit_text, form, Bounds, Cancel, CollectionType, Integer, Outcome, Stop, StorageBudget,
    StorageClass, Text, TextPayload, TextProfile, TextType, Value, ValueLimits,
};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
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
            .with_work_units(1 << 40),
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
    )
    .expect("the unit assembles");
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default()
                    .with_nodes(1 << 30)
                    .with_input_bytes(1 << 30)
                    .with_work_budget(1 << 40),
                &S6aRewardEvaluator,
            )
            .expect("the unit checks"),
    )
}

pub fn name(function: &str) -> QualifiedName {
    QualifiedName::unqualified(function).expect("an identifier")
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

/// Run `body` over an execution of `package` under `bounds`, stopping before
/// dispatch `stop_at` when one is named.
pub fn with_exec<R>(
    package: &CheckedPackage,
    bounds: &Bounds,
    stop_at: Option<StopAtStep>,
    body: impl FnOnce(&mut Exec<'_>) -> R,
) -> R {
    let units = [package.checker_record().checked()];
    let origins = CheckedOriginMaps {
        units: &units,
        expression: None,
    };
    let mut exec = Exec::new(bounds, &origins, StorageLimits::default());
    if let Some(stop_at) = stop_at {
        exec = exec.stopping_at(stop_at);
    }
    body(&mut exec)
}

/// One call's outcome, rendered (an `Evaluation` has no equality): its
/// verdict or stop, location, losses and live-occurrence peak, or its
/// failure. The stop record's step count and frames are diagnostic and read
/// separately.
pub struct Run {
    pub result: String,
    pub stop: Option<StopRecord>,
    /// The call stopped at a cancellation (a cancel or a stop-at-step), which
    /// is never a verdict.
    pub cancelled: bool,
}

fn rendered(result: Result<Evaluation, CallFailure>) -> Run {
    match result {
        Ok(evaluation) => Run {
            cancelled: matches!(
                evaluation.outcome,
                FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Cancelled { .. }))
            ),
            result: format!(
                "{:?} at {:?} losses {:?} peak {}",
                evaluation.outcome,
                evaluation.location,
                evaluation.losses,
                evaluation.peak_live_occurrences
            ),
            stop: evaluation.stop,
        },
        Err(failure) => Run {
            result: format!("{failure:?}"),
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
    let bounds = bounds(limits);
    let mut run =
        SuppliedRun::new(SuppliedLimits::default(), bounds.cancel().clone()).expect("a run");
    rendered(with_exec(package, &bounds, stop_at, |exec| {
        package.call_supplied(
            &name(function),
            arguments.to_vec(),
            &ObjectEnvironment::default(),
            exec,
            &mut run,
        )
    }))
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
    package: &CheckedPackage,
    function: &str,
    arguments: &[Value],
    limits: ValueLimits,
    session: filament_eval::SessionLimits,
    stop_at: Option<StopAtStep>,
) -> Run {
    let bounds = bounds(limits);
    let mut run =
        SuppliedRun::new(SuppliedLimits::default(), bounds.cancel().clone()).expect("a run");
    rendered(with_exec(package, &bounds, stop_at, |exec| {
        prepared.call(
            PreparedCall {
                entry: &name(function),
                arguments,
                environment: &ObjectEnvironment::default(),
                limits: &fsl_eval::execution::CallLimits { session },
                run: &mut run,
            },
            exec,
        )
    }))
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
    package: &CheckedPackage,
    function: &str,
    arguments: &[Value],
) -> Result<Evaluation, CallFailure> {
    let bounds = bounds(ROOMY);
    let mut run =
        SuppliedRun::new(SuppliedLimits::default(), bounds.cancel().clone()).expect("a run");
    with_exec(package, &bounds, None, |exec| {
        prepared.call(
            PreparedCall {
                entry: &name(function),
                arguments,
                environment: &ObjectEnvironment::default(),
                limits: &fsl_eval::execution::CallLimits {
                    session: Default::default(),
                },
                run: &mut run,
            },
            exec,
        )
    })
}

/// The bounds and workspace fixtures admit their argument values under: wide
/// enough that admission never refuses them, never cancelled.
struct Fixtures {
    bounds: Bounds,
    storage: StorageBudget,
}

static FIXTURES: LazyLock<Fixtures> = LazyLock::new(|| Fixtures {
    bounds: Bounds::new(ROOMY, Cancel::new()),
    storage: StorageBudget::new(StorageClass::Workspace, 1 << 28),
});

/// `bytes` as an admitted NFC text of at most 8 scalars.
pub fn admitted_text(bytes: &[u8]) -> Outcome<Text> {
    admit_text(
        &TextPayload::from_utf8(bytes).expect("text payload"),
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
