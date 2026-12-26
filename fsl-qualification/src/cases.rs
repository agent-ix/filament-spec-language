// SPDX-License-Identifier: AGPL-3.0-or-later
//! The matrix table (FR-564): each cell's inputs, as this crate's own bytes.

use filament_exact::{CancelCause, ValueLimits};
use filament_semantic_value::catalog::Category;
use fsl_analyze::analyze::DeadlineSupply;
use fsl_replay::ToolFailure;

use crate::matrix::{
    AnalyzeInput, ArgumentValue, BackendPlan, Cancellation, CaseInput, EngineItem, ExecuteArgument,
    ExecuteInput, FrontEndInput, FrontEndLimit, Input, MatrixCase, MatrixCell, MonitorInput,
    OutcomeKind, PluginSettlement, PopulationInput, ProveInput, RequestParameters, SubjectInput,
    Verb, WorkingDirectory,
};

/// Ample accounting for every fixture of the matrix.
const AMPLE: ValueLimits = ValueLimits {
    integer_bits: 1 << 20,
    decimal_digits: 1 << 20,
    scale_expansion: 1 << 20,
    text_input_bytes: 1 << 20,
    text_scalars: 1 << 20,
    normalized_scalars: 1 << 20,
    unit_edges: 1 << 20,
    value_occurrences: 1 << 20,
};

/// The parameters every case runs under unless its cell says otherwise.
const PARAMETERS: RequestParameters = RequestParameters {
    source_authority: "fsl-conformance",
    source_identity: "lifecycle",
    package_name: "conformance",
    accounting: AMPLE,
    max_window_values: 1 << 20,
    statistical_seed: 7,
    max_witnesses: 3,
    sampler: ("agent-ix", "filament.simulation.sampler/v1"),
    max_states: None,
};

/// `cell` with `parameters`, for the cell that states its own limit.
const fn under(cell: MatrixCell, parameters: RequestParameters) -> MatrixCell {
    match cell {
        MatrixCell::Case(case) => MatrixCell::Case(MatrixCase { parameters, ..case }),
        other => other,
    }
}

/// A value limit no value fits, so the first value built is refused.
const NO_VALUE_ROOM: RequestParameters = RequestParameters {
    accounting: ValueLimits {
        value_occurrences: 0,
        ..AMPLE
    },
    ..PARAMETERS
};

/// A scalar snapshot value fits, but the predicate's sequence does not.
const MONITOR_ONE_VALUE_OCCURRENCE: RequestParameters = RequestParameters {
    accounting: ValueLimits {
        value_occurrences: 1,
        ..AMPLE
    },
    ..PARAMETERS
};

/// FR-100-AC-6 and FR-281-AC-6 (a)'s `max_states` 1.
const ONE_STATE: RequestParameters = RequestParameters {
    max_states: Some(1),
    ..PARAMETERS
};

const fn input(file_name: &'static str, bytes: &'static [u8]) -> Input {
    Input { file_name, bytes }
}

/// FR-100-AC-1's `seven` and FR-100-AC-5's `id`.
const SPINE_RUN: Input = input(
    "spine-run.native",
    include_bytes!("../../tests/fixtures/spine-run.native"),
);

const fn execute_input(
    function: &'static str,
    arguments: &'static [ExecuteArgument],
    backend: BackendPlan,
) -> CaseInput {
    CaseInput::Execute(ExecuteInput {
        unit: SPINE_RUN,
        function,
        arguments,
        backend,
    })
}

/// `id(12)`: 12 is outside `Digit`.
const ID_12: &[ExecuteArgument] = &[ExecuteArgument {
    parameter: "x",
    value: ArgumentValue::Integer(12),
}];

/// FR-275-AC-1's source: a record and two functions, one of which is `seven`.
const COMPILE: Input = input(
    "spine-compile.native",
    include_bytes!("../../tests/fixtures/spine-compile.native"),
);

/// FR-100-AC-5's `inv`: `1 / x` over an `Int[0, 9]` is `ill_typed`.
const ILL_TYPED: Input = input(
    "ill-typed.native",
    include_bytes!("../../fsl-conformance/cases/ill-typed.native"),
);

/// FR-218-AC-5's `repeat` whose body is only a `check`, over the counter
/// model.
const REPEAT_NO_PROGRESS: Input = input(
    "repeat-no-progress.native",
    include_bytes!("../../fsl-conformance/cases/repeat-no-progress.native"),
);

/// The counter model with the temporal clauses `P`, `Q` and `F`.
const COUNTER_MONITOR: Input = input(
    "counter-monitor.native",
    include_bytes!("../../fsl-conformance/cases/counter-monitor.native"),
);

const COUNTER_MONITOR_VALUE_LIMIT: Input = input(
    "counter-monitor-value-limit.native",
    br#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t0 = "filament.temporal.infinite-trace/v1";
model M = "test/counter";
function pairFits using v(x: Integer): Boolean pure { let s: Sequence<Integer>[2, 2] = sequence[x, x] in size(s) = 2 }
temporal P using t0 over (c: M::Counter) clock "model-steps" on origin { always holds(pairFits(c.value)) }
"#,
);

/// The Counter subject (FR-564 "The analyze fixtures"): `model M =
/// "test/counter-step"` and the clause `P`, which holds at values 0 and 1 and
/// breaks at 2.
const COUNTER_STEP: Input = input(
    "counter-step.native",
    include_bytes!("../../fsl-conformance/cases/counter-step.native"),
);
const COUNTER_STEP_PACKAGE: Input = input(
    "counter-step-package.json",
    include_bytes!("../../fsl-conformance/cases/counter-step-package.json"),
);
const COUNTER_STEP_V0: Input = input(
    "counter-step-v0.json",
    include_bytes!("../../fsl-conformance/cases/counter-step-v0.json"),
);
/// FR-281-AC-11's model: `setTo(n: Integer)` modifies an unbounded field.
const COUNTER_UNBOUNDED: Input = input(
    "counter-unbounded.native",
    include_bytes!("../../fsl-conformance/cases/counter-unbounded.native"),
);
const COUNTER_UNBOUNDED_PACKAGE: Input = input(
    "counter-unbounded-package.json",
    include_bytes!("../../fsl-conformance/cases/counter-unbounded-package.json"),
);
const COUNTER_UNBOUNDED_V0: Input = input(
    "counter-unbounded-v0.json",
    include_bytes!("../../fsl-conformance/cases/counter-unbounded-v0.json"),
);
/// The Link subject (ADR-028 §15.4): `probability >= 0.95 [ eventually
/// holds(m.delivered) ]` under every scheduler.
const LINK: Input = input(
    "link-unit.native",
    include_bytes!("../../fsl-conformance/cases/link-unit.native"),
);
const LINK_PACKAGE: Input = input(
    "link-package.json",
    include_bytes!("../../fsl-conformance/cases/link-package.json"),
);
const LINK_S0: Input = input(
    "link-s0.json",
    include_bytes!("../../fsl-conformance/cases/link-s0.json"),
);

const COUNTER_PACKAGE: Input = input(
    "counter-package.json",
    include_bytes!("../../fsl-conformance/cases/counter-package.json"),
);

/// The counter snapshots `v0` to `v3`: one counter `c1` with that `value`.
const COUNTER_SNAPSHOTS: &[Input] = &[
    input(
        "counter-v0.json",
        include_bytes!("../../fsl-conformance/cases/counter-v0.json"),
    ),
    input(
        "counter-v1.json",
        include_bytes!("../../fsl-conformance/cases/counter-v1.json"),
    ),
    input(
        "counter-v2.json",
        include_bytes!("../../fsl-conformance/cases/counter-v2.json"),
    ),
    input(
        "counter-v3.json",
        include_bytes!("../../fsl-conformance/cases/counter-v3.json"),
    ),
    input(
        "counter-out-of-range.json",
        include_bytes!("../../fsl-conformance/cases/counter-out-of-range.json"),
    ),
];

/// A three-position finite trace over `v0` to `v2`.
const TRACE_FINITE: Input = input(
    "trace-finite.json",
    include_bytes!("../../fsl-conformance/cases/trace-finite.json"),
);
/// A lasso of the prefix `v0`, `v1` and the loop `v2`, `v3`.
const TRACE_LASSO: Input = input(
    "trace-lasso.json",
    include_bytes!("../../fsl-conformance/cases/trace-lasso.json"),
);
/// A finite trace whose second position is a snapshot FR-106 admission
/// refuses: its `value` is 9, outside `Int[0, 3]`.
const TRACE_OUT_OF_RANGE: Input = input(
    "trace-out-of-range.json",
    include_bytes!("../../fsl-conformance/cases/trace-out-of-range.json"),
);

/// FR-280-AC-6: a universe naming a population the package does not declare.
const UNDECLARED_POPULATION: PopulationInput = PopulationInput {
    package: "test/service",
    node: "ix://test/service/ghost",
    keys: &["s"],
};

const COUNTER_POPULATION: PopulationInput = PopulationInput {
    package: "test/counter-step",
    node: "ix://test/counter-step/counters",
    keys: &["c1"],
};

const COUNTER_STEP_SUBJECT: SubjectInput = SubjectInput {
    unit: COUNTER_STEP,
    packages: &[COUNTER_STEP_PACKAGE],
    snapshots: &[COUNTER_STEP_V0],
    initial: &[("test", "v0")],
    population: COUNTER_POPULATION,
};

const COUNTER_STEP_UNDECLARED_SUBJECT: SubjectInput = SubjectInput {
    population: UNDECLARED_POPULATION,
    ..COUNTER_STEP_SUBJECT
};

const COUNTER_UNBOUNDED_SUBJECT: SubjectInput = SubjectInput {
    unit: COUNTER_UNBOUNDED,
    packages: &[COUNTER_UNBOUNDED_PACKAGE],
    snapshots: &[COUNTER_UNBOUNDED_V0],
    initial: &[("test", "v0")],
    population: PopulationInput {
        package: "test/counter-unbounded",
        node: "ix://test/counter-unbounded/counters",
        keys: &["c1"],
    },
};

const LINK_SUBJECT: SubjectInput = SubjectInput {
    unit: LINK,
    packages: &[LINK_PACKAGE],
    snapshots: &[LINK_S0],
    initial: &[("test", "s0")],
    population: PopulationInput {
        package: "test/link",
        node: "ix://test/link/msgs",
        keys: &["m"],
    },
};

/// The Link subject with a population from a different package. The checked
/// package is admitted so analyze reaches the binding's wrong-role refusal.
const LINK_UNDECLARED_SUBJECT: SubjectInput = SubjectInput {
    population: UNDECLARED_POPULATION,
    ..LINK_SUBJECT
};

const EN1_ITEM: EngineItem = EngineItem::Clause;
/// A clause item with the `unsupported` disposition (FR-281-AC-3).
const UNSUPPORTED_CLAUSE: EngineItem = EngineItem::UnsupportedClause;
const EN5_ITEM: EngineItem = EngineItem::Exact { claim: "Likely" };

const fn monitor_input(trace: Input, clauses: &'static [&'static str]) -> MonitorInput {
    MonitorInput {
        unit: COUNTER_MONITOR,
        packages: &[COUNTER_PACKAGE],
        snapshots: COUNTER_SNAPSHOTS,
        trace,
        clauses,
        population: "ix://test/counter/counters",
        key: "c1",
    }
}

/// The `s3.nodes` counter of [`COMPILE`] less one.
const COMPILE_S3_NODES_BELOW: u64 = 10;
const fn front_end(unit: Input, limit: FrontEndLimit) -> FrontEndInput {
    FrontEndInput {
        unit,
        packages: &[],
        limit,
    }
}

const fn case(
    verb: Verb,
    kind: OutcomeKind,
    input: CaseInput,
    cancellation: Cancellation,
    expected_category: Category,
    expected_exit: u8,
) -> MatrixCell {
    MatrixCell::Case(MatrixCase {
        verb,
        kind,
        input,
        parameters: PARAMETERS,
        cancellation,
        working_directory: WorkingDirectory::NewEmpty,
        expected_category,
        expected_exit,
    })
}

const fn not_applicable(verb: Verb, kind: OutcomeKind, reason: &'static str) -> MatrixCell {
    MatrixCell::NotApplicable { verb, kind, reason }
}

/// FR-564 reason 1.
const NO_CLAIM: &str = "`check` and `package` decide no claim.";
/// FR-564 reason 2.
const NO_BACKEND: &str = "The operation runs no backend or tool outside FSL's evaluator. Its \
    internal faults are FR-285's internal failure and are covered there (FR-285-AC-3).";
/// FR-564 reason 4.
const NO_VERDICT: &str = "`execute` returns a value: a `Boolean` `false` is a completed value, \
    category success, and an undefined evaluation is category undefined, which is not a matrix \
    kind. A clause verdict is the clause-run path's (FR-109), reached through `monitor`.";
/// FR-564 reason 3.
const CHECK_REFUSES: &str = "Every refusal other than an unsupported construct is made by \
    `check` (S3) before `package` runs.";

const DEADLINE: Cancellation = Cancellation::BeforeCall(CancelCause::Deadline);
const REQUESTED: Cancellation = Cancellation::BeforeCall(CancelCause::Requested);

static MATRIX: &[MatrixCell] = &[
    // check
    case(
        Verb::Check,
        OutcomeKind::Success,
        CaseInput::Check(front_end(COMPILE, FrontEndLimit::Default)),
        Cancellation::None,
        Category::Success,
        0,
    ),
    not_applicable(Verb::Check, OutcomeKind::Violation, NO_CLAIM),
    case(
        Verb::Check,
        OutcomeKind::Refusal,
        CaseInput::Check(front_end(ILL_TYPED, FrontEndLimit::Default)),
        Cancellation::None,
        Category::Refusal,
        20,
    ),
    case(
        Verb::Check,
        OutcomeKind::Unsupported,
        CaseInput::Check(FrontEndInput {
            unit: REPEAT_NO_PROGRESS,
            packages: &[COUNTER_PACKAGE],
            limit: FrontEndLimit::Default,
        }),
        Cancellation::None,
        Category::Unsupported,
        21,
    ),
    case(
        Verb::Check,
        OutcomeKind::Timeout,
        CaseInput::Check(front_end(COMPILE, FrontEndLimit::Default)),
        DEADLINE,
        Category::Incomplete,
        22,
    ),
    case(
        Verb::Check,
        OutcomeKind::Cancellation,
        CaseInput::Check(front_end(COMPILE, FrontEndLimit::Default)),
        REQUESTED,
        Category::Incomplete,
        22,
    ),
    case(
        Verb::Check,
        OutcomeKind::Incomplete,
        CaseInput::Check(front_end(
            COMPILE,
            FrontEndLimit::S3Nodes(COMPILE_S3_NODES_BELOW),
        )),
        Cancellation::None,
        Category::Incomplete,
        22,
    ),
    not_applicable(Verb::Check, OutcomeKind::ToolFailure, NO_BACKEND),
    // package
    case(
        Verb::Package,
        OutcomeKind::Success,
        CaseInput::Package(front_end(COMPILE, FrontEndLimit::Default)),
        Cancellation::None,
        Category::Success,
        0,
    ),
    not_applicable(Verb::Package, OutcomeKind::Violation, NO_CLAIM),
    not_applicable(Verb::Package, OutcomeKind::Refusal, CHECK_REFUSES),
    case(
        Verb::Package,
        OutcomeKind::Unsupported,
        CaseInput::Package(FrontEndInput {
            unit: REPEAT_NO_PROGRESS,
            packages: &[COUNTER_PACKAGE],
            limit: FrontEndLimit::Default,
        }),
        Cancellation::None,
        Category::Unsupported,
        21,
    ),
    case(
        Verb::Package,
        OutcomeKind::Timeout,
        CaseInput::Package(front_end(COMPILE, FrontEndLimit::Default)),
        DEADLINE,
        Category::Incomplete,
        22,
    ),
    case(
        Verb::Package,
        OutcomeKind::Cancellation,
        CaseInput::Package(front_end(COMPILE, FrontEndLimit::Default)),
        REQUESTED,
        Category::Incomplete,
        22,
    ),
    case(
        Verb::Package,
        OutcomeKind::Incomplete,
        CaseInput::Package(front_end(
            COMPILE,
            FrontEndLimit::OutputBytesOneBelowEmitted,
        )),
        Cancellation::None,
        Category::Incomplete,
        22,
    ),
    not_applicable(Verb::Package, OutcomeKind::ToolFailure, NO_BACKEND),
    // execute
    case(
        Verb::Execute,
        OutcomeKind::Success,
        execute_input("seven", &[], BackendPlan::Interpreter),
        Cancellation::None,
        Category::Success,
        0,
    ),
    not_applicable(Verb::Execute, OutcomeKind::Violation, NO_VERDICT),
    case(
        Verb::Execute,
        OutcomeKind::Refusal,
        execute_input("id", ID_12, BackendPlan::Interpreter),
        Cancellation::None,
        Category::Refusal,
        20,
    ),
    case(
        Verb::Execute,
        OutcomeKind::Unsupported,
        execute_input("seven", &[], BackendPlan::JitNotSupplied),
        Cancellation::None,
        Category::Unsupported,
        21,
    ),
    case(
        Verb::Execute,
        OutcomeKind::Timeout,
        execute_input("seven", &[], BackendPlan::Interpreter),
        DEADLINE,
        Category::Incomplete,
        22,
    ),
    case(
        Verb::Execute,
        OutcomeKind::Cancellation,
        execute_input("seven", &[], BackendPlan::Interpreter),
        REQUESTED,
        Category::Incomplete,
        22,
    ),
    under(
        case(
            Verb::Execute,
            OutcomeKind::Incomplete,
            execute_input("seven", &[], BackendPlan::Interpreter),
            Cancellation::None,
            Category::Incomplete,
            22,
        ),
        NO_VALUE_ROOM,
    ),
    case(
        Verb::Execute,
        OutcomeKind::ToolFailure,
        execute_input("seven", &[], BackendPlan::FaultInjecting),
        Cancellation::None,
        Category::InternalFailure,
        30,
    ),
    // analyze
    case(
        Verb::Analyze,
        OutcomeKind::Success,
        CaseInput::Analyze(AnalyzeInput::Engine {
            subject: LINK_SUBJECT,
            item: EN5_ITEM,
            deadline: DeadlineSupply::Unbounded,
        }),
        Cancellation::None,
        Category::Success,
        0,
    ),
    case(
        Verb::Analyze,
        OutcomeKind::Violation,
        CaseInput::Analyze(AnalyzeInput::Engine {
            subject: COUNTER_STEP_SUBJECT,
            item: EN1_ITEM,
            deadline: DeadlineSupply::Unbounded,
        }),
        Cancellation::None,
        Category::Violation,
        10,
    ),
    case(
        Verb::Analyze,
        OutcomeKind::Refusal,
        CaseInput::Analyze(AnalyzeInput::Engine {
            subject: LINK_UNDECLARED_SUBJECT,
            item: EN5_ITEM,
            deadline: DeadlineSupply::Unbounded,
        }),
        Cancellation::None,
        Category::Refusal,
        20,
    ),
    case(
        Verb::Analyze,
        OutcomeKind::Unsupported,
        CaseInput::Analyze(AnalyzeInput::Engine {
            subject: COUNTER_STEP_SUBJECT,
            item: UNSUPPORTED_CLAUSE,
            deadline: DeadlineSupply::Unbounded,
        }),
        Cancellation::None,
        Category::Unsupported,
        21,
    ),
    case(
        Verb::Analyze,
        OutcomeKind::Timeout,
        CaseInput::Analyze(AnalyzeInput::Engine {
            subject: LINK_SUBJECT,
            item: EN5_ITEM,
            deadline: DeadlineSupply::Milliseconds(1),
        }),
        DEADLINE,
        Category::Incomplete,
        22,
    ),
    case(
        Verb::Analyze,
        OutcomeKind::Cancellation,
        CaseInput::Analyze(AnalyzeInput::Engine {
            subject: LINK_SUBJECT,
            item: EN5_ITEM,
            deadline: DeadlineSupply::Unbounded,
        }),
        REQUESTED,
        Category::Incomplete,
        22,
    ),
    under(
        case(
            Verb::Analyze,
            OutcomeKind::Incomplete,
            CaseInput::Analyze(AnalyzeInput::Engine {
                subject: COUNTER_STEP_SUBJECT,
                item: EN1_ITEM,
                deadline: DeadlineSupply::Unbounded,
            }),
            Cancellation::None,
            Category::Incomplete,
            22,
        ),
        ONE_STATE,
    ),
    not_applicable(Verb::Analyze, OutcomeKind::ToolFailure, NO_BACKEND),
    // monitor
    case(
        Verb::Monitor,
        OutcomeKind::Success,
        CaseInput::Monitor(monitor_input(TRACE_LASSO, &["Q"])),
        Cancellation::None,
        Category::Success,
        0,
    ),
    case(
        Verb::Monitor,
        OutcomeKind::Violation,
        CaseInput::Monitor(monitor_input(TRACE_FINITE, &["P"])),
        Cancellation::None,
        Category::Violation,
        10,
    ),
    case(
        Verb::Monitor,
        OutcomeKind::Refusal,
        CaseInput::Monitor(monitor_input(TRACE_OUT_OF_RANGE, &["P"])),
        Cancellation::None,
        Category::Refusal,
        20,
    ),
    case(
        Verb::Monitor,
        OutcomeKind::Unsupported,
        CaseInput::Monitor(monitor_input(TRACE_LASSO, &["F"])),
        Cancellation::None,
        Category::Unsupported,
        21,
    ),
    case(
        Verb::Monitor,
        OutcomeKind::Timeout,
        CaseInput::Monitor(monitor_input(TRACE_FINITE, &["P"])),
        DEADLINE,
        Category::Incomplete,
        22,
    ),
    case(
        Verb::Monitor,
        OutcomeKind::Cancellation,
        CaseInput::Monitor(monitor_input(TRACE_FINITE, &["P"])),
        REQUESTED,
        Category::Incomplete,
        22,
    ),
    under(
        case(
            Verb::Monitor,
            OutcomeKind::Incomplete,
            CaseInput::Monitor(MonitorInput {
                unit: COUNTER_MONITOR_VALUE_LIMIT,
                ..monitor_input(TRACE_FINITE, &["P"])
            }),
            Cancellation::None,
            Category::Incomplete,
            22,
        ),
        MONITOR_ONE_VALUE_OCCURRENCE,
    ),
    not_applicable(Verb::Monitor, OutcomeKind::ToolFailure, NO_BACKEND),
    // prove (FSL half)
    case(
        Verb::Prove,
        OutcomeKind::Success,
        CaseInput::Prove(ProveInput::Provider {
            subject: LINK_SUBJECT,
            item: EN5_ITEM,
        }),
        Cancellation::None,
        Category::Success,
        0,
    ),
    case(
        Verb::Prove,
        OutcomeKind::Violation,
        CaseInput::Prove(ProveInput::Provider {
            subject: COUNTER_STEP_SUBJECT,
            item: EN1_ITEM,
        }),
        Cancellation::None,
        Category::Violation,
        10,
    ),
    case(
        Verb::Prove,
        OutcomeKind::Refusal,
        CaseInput::Prove(ProveInput::Provider {
            subject: COUNTER_STEP_UNDECLARED_SUBJECT,
            item: EN1_ITEM,
        }),
        Cancellation::None,
        Category::Refusal,
        20,
    ),
    case(
        Verb::Prove,
        OutcomeKind::Unsupported,
        CaseInput::Prove(ProveInput::Provider {
            subject: COUNTER_UNBOUNDED_SUBJECT,
            item: EN1_ITEM,
        }),
        Cancellation::None,
        Category::Unsupported,
        21,
    ),
    case(
        Verb::Prove,
        OutcomeKind::Timeout,
        CaseInput::Prove(ProveInput::Plugin(PluginSettlement::TimedOut)),
        Cancellation::None,
        Category::Incomplete,
        22,
    ),
    case(
        Verb::Prove,
        OutcomeKind::Cancellation,
        CaseInput::Prove(ProveInput::Plugin(PluginSettlement::Cancelled(
            CancelCause::Requested,
        ))),
        Cancellation::None,
        Category::Incomplete,
        22,
    ),
    under(
        case(
            Verb::Prove,
            OutcomeKind::Incomplete,
            CaseInput::Prove(ProveInput::Provider {
                subject: COUNTER_STEP_SUBJECT,
                item: EN1_ITEM,
            }),
            Cancellation::None,
            Category::Incomplete,
            22,
        ),
        ONE_STATE,
    ),
    case(
        Verb::Prove,
        OutcomeKind::ToolFailure,
        CaseInput::Prove(ProveInput::Plugin(PluginSettlement::Failed(
            ToolFailure::Crash,
        ))),
        Cancellation::None,
        Category::InternalFailure,
        30,
    ),
];

/// The matrix cells in FR-564's verb then kind order.
#[must_use]
pub fn lifecycle_matrix() -> &'static [MatrixCell] {
    MATRIX
}

/// FR-633's `analyze` cell over a task set: ADR-026 §12's `Ctl` beside the
/// Counter-step model, whose `schedulable CtlFp on Ctl under fixed_priority;`
/// EN-7 proves in closed form. It is a further cell of the `analyze` row,
/// beside the lifecycle matrix's one case per outcome kind.
#[must_use]
pub fn task_set_case() -> MatrixCase {
    MatrixCase {
        verb: Verb::Analyze,
        kind: OutcomeKind::Success,
        input: CaseInput::Analyze(AnalyzeInput::Engine {
            subject: SubjectInput {
                unit: input(
                    "counter-step-ctl.native",
                    include_bytes!("../../fsl-conformance/cases/counter-step-ctl.native"),
                ),
                ..COUNTER_STEP_SUBJECT
            },
            item: EngineItem::Schedulability { claim: "CtlFp" },
            deadline: DeadlineSupply::Unbounded,
        }),
        parameters: PARAMETERS,
        cancellation: Cancellation::None,
        working_directory: WorkingDirectory::NewEmpty,
        expected_category: Category::Success,
        expected_exit: 0,
    }
}
#[cfg(test)]
mod differential_route_tests {
    use super::{case, LINK, LINK_SUBJECT};
    use crate::differential::{
        run_differential, DifferentialLimits, DifferentialReport, GeneratedModel, NamedRoute,
        RouteResult,
    };
    use crate::matrix::{
        AnalyzeInput, Cancellation, CaseInput, EngineItem, Input, MatrixCell, OutcomeKind, Verb,
    };
    use crate::{lifecycle_matrix, run_case, Report};
    use filament_exact::{Bounds, Cancel, Stop};
    use filament_semantic_value::catalog::Category;
    use fsl_analyze::analyze::DeadlineSupply;
    use ix_trace_rs::trace;

    const SEED: u64 = 0x5145_4C2D_3334_3534;

    fn generated_link_models() -> impl Iterator<Item = GeneratedModel> {
        (0..6_u64).map(|index| {
            let mut source = std::str::from_utf8(LINK.bytes)
                .expect("the checked fixture is UTF-8")
                .to_owned();
            let fail_a = ((SEED ^ index.wrapping_mul(0x9E37_79B9)) % 3) + 1;
            source = source.replace(
                "true: 1, false: 9",
                &format!("true: {fail_a}, false: {}", 10 - fail_a),
            );
            source.push_str(
                "\nprobabilistic GeneratedStat using ev on M over (m: M::Msg) under Even on origin \
                 with alpha 0.01, beta 0.01, indifference 0.01 \
                 { probability >= 0.8 [ eventually[0,2] holds(m.delivered) ] }\n\
                 probabilistic GeneratedExact using ev on M over (m: M::Msg) under Even on origin \
                 { probability >= 0.8 [ eventually[0,2] holds(m.delivered) ] }\n",
            );
            GeneratedModel {
                seed: SEED,
                index,
                source: source.into_bytes(),
            }
        })
    }

    #[derive(Debug, Eq, PartialEq)]
    enum ProbabilityEvidence {
        Sampled {
            decision: bool,
            lower: (i64, i64),
            upper: (i64, i64),
        },
        Exact {
            decision: bool,
            value: (i64, i64),
        },
    }

    #[derive(Debug, Eq, PartialEq)]
    struct ProbabilityObservation {
        category: String,
        exit_code: u8,
        evidence: ProbabilityEvidence,
    }

    fn rational(
        value: &serde_json::Value,
        bounds: &Bounds,
    ) -> Result<Option<(i64, i64)>, Stop> {
        let Some(numerator) = value["numerator"].as_str().and_then(|s| s.parse::<i64>().ok())
        else {
            return Ok(None);
        };
        let Some(denominator) = value["denominator"]
            .as_str()
            .and_then(|s| s.parse::<i64>().ok())
        else {
            return Ok(None);
        };
        if denominator <= 0 {
            return Ok(None);
        }
        bounds.poll()?;
        let operand_bits = |value: i64| {
            let magnitude = value.unsigned_abs();
            if magnitude == 0 {
                1
            } else {
                u64::from(magnitude.ilog2() + 1)
            }
        };
        bounds.check(
            filament_exact::LimitKind::IntegerBits,
            operand_bits(numerator).max(operand_bits(denominator)),
        )?;
        Ok(Some((numerator, denominator)))
    }

    fn route(
        model: &GeneratedModel,
        item: EngineItem,
    ) -> RouteResult<ProbabilityObservation, String> {
        let cancel = Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(
            fsl_foundation::default_value_limits(),
            &cancel,
        );
        let source = Box::leak(model.source.clone().into_boxed_slice());
        let mut subject = LINK_SUBJECT;
        subject.unit = Input {
            file_name: "generated-link.native",
            bytes: source,
        };
        let MatrixCell::Case(mut case) = case(
            Verb::Analyze,
            OutcomeKind::Success,
            CaseInput::Analyze(AnalyzeInput::Engine {
                subject,
                item,
                deadline: DeadlineSupply::Unbounded,
            }),
            Cancellation::None,
            Category::Success,
            0,
        ) else {
            unreachable!("case() constructs an applicable matrix case")
        };
        case.parameters.statistical_seed = model.seed.wrapping_add(model.index);
        let outcome = match run_case(&case) {
            Ok(outcome) => outcome,
            Err(error) => {
                let message = format!("case-error:{error}");
                if let Some(stop) = error.stop {
                    return RouteResult::Stopped(stop);
                }
                return RouteResult::NonDecision(message);
            }
        };
        let category = format!("{:?}", outcome.category());
        let exit_code = outcome.exit_code();
        let Report::Document(document) = outcome.report() else {
            return RouteResult::NonDecision("unexpected-item-report".to_owned());
        };
        let bytes = match fsl_command::outcome_format::outcome_document_bytes(document.as_ref()) {
            Ok(bytes) => bytes,
            Err(error) => return RouteResult::NonDecision(format!("serialization:{error}")),
        };
        let wire: serde_json::Value = match serde_json::from_slice(&bytes) {
            Ok(wire) => wire,
            Err(error) => return RouteResult::NonDecision(format!("serialization:{error}")),
        };
        let item = &wire["items"][0];
        let observation = if item["result"] == "measured" {
            let decision = match item["verdict"]["decision"]["type"].as_str() {
                Some("accepted") => true,
                Some("rejected") => false,
                _ => return RouteResult::NonDecision(format!("unclassified-sample:{item}")),
            };
            let lower = match rational(
                &item["verdict"]["interval"]["lower"],
                &bounds,
            ) {
                Ok(Some(value)) => value,
                Ok(None) => {
                    return RouteResult::NonDecision(format!("sample-without-lower-bound:{item}"))
                }
                Err(stop) => return RouteResult::Stopped(stop),
            };
            let upper = match rational(
                &item["verdict"]["interval"]["upper"],
                &bounds,
            ) {
                Ok(Some(value)) => value,
                Ok(None) => {
                    return RouteResult::NonDecision(format!("sample-without-upper-bound:{item}"))
                }
                Err(stop) => return RouteResult::Stopped(stop),
            };
            ProbabilityEvidence::Sampled {
                decision,
                lower,
                upper,
            }
        } else {
            let decision = match item["result"].as_str() {
                Some("proved") => true,
                Some("disproved") => false,
                _ => return RouteResult::NonDecision(format!("unclassified-exact:{item}")),
            };
            let value = match rational(
                &item["basis"]["entries"][0]["value"]["value"],
                &bounds,
            ) {
                Ok(Some(value)) => value,
                Ok(None) => {
                    return RouteResult::NonDecision(format!("exact-without-value:{item}"))
                }
                Err(stop) => return RouteResult::Stopped(stop),
            };
            ProbabilityEvidence::Exact { decision, value }
        };
        RouteResult::Decided(ProbabilityObservation {
            category,
            exit_code,
            evidence: observation,
        })
    }

    /// TC-3211: generated decided samples must contain the exact route value
    /// within their reported confidence interval, with matching decisions.
    #[trace("TC-3211")]
    #[test]
    fn generated_sampler_and_exact_routes_agree() {
        let report: DifferentialReport<ProbabilityObservation, String> = run_differential(
            generated_link_models(),
            NamedRoute::new("sampler", |model: &GeneratedModel| {
                route(
                    model,
                    EngineItem::Statistical {
                        claim: "GeneratedStat",
                    },
                )
            }),
            NamedRoute::new("exact", |model: &GeneratedModel| {
                route(
                    model,
                    EngineItem::Exact {
                        claim: "GeneratedExact",
                    },
                )
            }),
            |sampled, exact| {
                sampled.category == exact.category
                    && sampled.exit_code == exact.exit_code
                    && match (&sampled.evidence, &exact.evidence) {
                        (
                            ProbabilityEvidence::Sampled {
                                decision: sampled_decision,
                                lower,
                                upper,
                            },
                            ProbabilityEvidence::Exact {
                                decision: exact_decision,
                                value,
                            },
                        ) => {
                            sampled_decision == exact_decision
                                && lower.0 as i128 * value.1 as i128
                                    <= value.0 as i128 * lower.1 as i128
                                && value.0 as i128 * upper.1 as i128
                                    <= upper.0 as i128 * value.1 as i128
                        }
                        _ => false,
                    }
            },
            DifferentialLimits {
                max_models: 6,
                max_retained: 6,
            },
        );
        assert_eq!(report.generated, 6);
        let exclusions: Vec<_> = report
            .exclusions
            .iter()
            .map(|exclusion| {
                (
                    exclusion.model.seed,
                    exclusion.model.index,
                    exclusion.left.as_deref(),
                    exclusion.right.as_deref(),
                )
            })
            .collect();
        assert!(
            report.comparable > 0,
            "at least one pair must decide; exclusions: {exclusions:?}"
        );
        let findings: Vec<_> = report
            .findings
            .iter()
            .map(|finding| {
                (
                    finding.model.seed,
                    finding.model.index,
                    String::from_utf8_lossy(&finding.model.source),
                    &finding.left,
                    &finding.right,
                )
            })
            .collect();
        assert_eq!(report.disagreements, 0, "generated findings: {findings:?}");
    }

    /// The package and monitor cells check and emit under one cancel owner and
    /// one set of limits.
    #[test]
    fn package_and_monitor_cells_keep_one_cancel_owner() {
        for cell in lifecycle_matrix() {
            let MatrixCell::Case(case) = cell else { continue };
            let pinned = matches!(
                (case.verb, case.kind),
                (Verb::Package, OutcomeKind::Success | OutcomeKind::Incomplete)
                    | (Verb::Monitor, OutcomeKind::Incomplete)
            );
            if !pinned {
                continue;
            }
            let name = format!("{}/{}", case.verb.name(), case.kind.name());
            let outcome = run_case(case).unwrap_or_else(|error| panic!("{name}: {error}"));
            assert_eq!(outcome.category(), case.expected_category, "{name}");
            assert_eq!(outcome.exit_code(), case.expected_exit, "{name}");
        }
    }
}
