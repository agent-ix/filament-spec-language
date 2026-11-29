// SPDX-License-Identifier: AGPL-3.0-or-later
//! The matrix table (FR-564): each cell's inputs, as this crate's own bytes.

use filament_exact::{CancelCause, ScalarLimits};
use filament_semantic_value::catalog::Category;
use fsl_analyze::analyze::DeadlineSupply;
use fsl_replay::ToolFailure;

use crate::matrix::{
    AnalyzeInput, ArgumentValue, BackendPlan, Cancellation, CaseInput, EngineItem, ExecuteArgument,
    ExecuteInput, FrontEndInput, FrontEndLimit, Input, MatrixCase, MatrixCell, MonitorInput,
    OutcomeKind, PluginSettlement, PopulationInput, ProveInput, RequestParameters, SubjectInput,
    Verb, WorkingDirectory,
};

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
    use crate::{run_case, Report};
    use filament_exact::{Integer, Rational};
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

    #[derive(Clone, Debug, Eq, PartialEq)]
    enum ProbabilityEvidence {
        Sampled {
            decision: bool,
            lower: Rational,
            upper: Rational,
        },
        Exact {
            decision: bool,
            value: Rational,
        },
    }

    #[derive(Clone, Debug, Eq, PartialEq)]
    struct ProbabilityObservation {
        category: String,
        exit_code: u8,
        evidence: ProbabilityEvidence,
    }

    fn rational(value: &serde_json::Value) -> Option<Rational> {
        let numerator = value["numerator"].as_str()?.parse::<Integer>().ok()?;
        let denominator = value["denominator"].as_str()?.parse::<Integer>().ok()?;
        Rational::new(numerator, denominator).ok()
    }

    fn route(
        model: &GeneratedModel,
        item: EngineItem,
    ) -> RouteResult<ProbabilityObservation, String> {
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
            Err(error) => return RouteResult::NonDecision(format!("case-error:{error}")),
        };
        let category = format!("{:?}", outcome.category());
        let exit_code = outcome.exit_code();
        let Report::Document(document) = outcome.report() else {
            return RouteResult::NonDecision("unexpected-item-report".to_owned());
        };
        let wire = match serde_json::to_value(document.as_ref()) {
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
            let Some(lower) = rational(&item["verdict"]["interval"]["lower"]) else {
                return RouteResult::NonDecision(format!("sample-without-lower-bound:{item}"));
            };
            let Some(upper) = rational(&item["verdict"]["interval"]["upper"]) else {
                return RouteResult::NonDecision(format!("sample-without-upper-bound:{item}"));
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
            let Some(value) = rational(&item["basis"]["entries"][0]["value"]["value"]) else {
                return RouteResult::NonDecision(format!("exact-without-value:{item}"));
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
                        ) => sampled_decision == exact_decision && lower <= value && value <= upper,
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
}

/// Ample accounting for every fixture of the matrix.
const AMPLE: ScalarLimits = ScalarLimits {
    integer_bits: 1 << 20,
    decimal_digits: 1 << 20,
    scale_expansion: 1 << 20,
    text_input_bytes: 1 << 20,
    text_scalars: 1 << 20,
    normalized_scalars: 1 << 20,
    unit_edges: 1 << 20,
    value_occurrences: 1 << 20,
    work_units: 1 << 30,
    result_units: 1 << 30,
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

/// FR-283-AC-12's `work_units` 0.
const NO_WORK: RequestParameters = RequestParameters {
    accounting: ScalarLimits {
        work_units: 0,
        ..AMPLE
    },
    ..PARAMETERS
};

/// FR-100-AC-6's `work_units` 0 and FR-281-AC-6 (a)'s `max_states` 1.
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
    include_bytes!("../cases/ill-typed.native"),
);

/// FR-218-AC-5's `repeat` whose body is only a `check`, over the counter
/// model.
const REPEAT_NO_PROGRESS: Input = input(
    "repeat-no-progress.native",
    include_bytes!("../cases/repeat-no-progress.native"),
);

/// FR-185-AC-12's still-unsupported workload over unrelated object types.
const MIXED_WORKLOAD: Input = input(
    "mixed-workload.native",
    include_bytes!("../cases/mixed-workload.native"),
);
const MIXED_WORKLOAD_PACKAGE: Input = input(
    "mixed-workload-package.json",
    include_bytes!("../cases/mixed-workload-package.json"),
);

/// `Service` with the probabilistic claim `Two` (FR-188).
const SERVICE_CLAIM: Input = input(
    "service-claim.native",
    include_bytes!("../cases/service-claim.native"),
);

/// The counter model with the temporal clauses `P`, `Q` and `F`.
const COUNTER_MONITOR: Input = input(
    "counter-monitor.native",
    include_bytes!("../cases/counter-monitor.native"),
);

/// The Counter subject (FR-564 "The analyze fixtures"): `model M =
/// "test/counter-step"` and the clause `P`, which holds at values 0 and 1 and
/// breaks at 2.
const COUNTER_STEP: Input = input(
    "counter-step.native",
    include_bytes!("../cases/counter-step.native"),
);
const COUNTER_STEP_PACKAGE: Input = input(
    "counter-step-package.json",
    include_bytes!("../cases/counter-step-package.json"),
);
const COUNTER_STEP_V0: Input = input(
    "counter-step-v0.json",
    include_bytes!("../cases/counter-step-v0.json"),
);
/// FR-281-AC-11's model: `setTo(n: Integer)` modifies an unbounded field.
const COUNTER_UNBOUNDED: Input = input(
    "counter-unbounded.native",
    include_bytes!("../cases/counter-unbounded.native"),
);
const COUNTER_UNBOUNDED_PACKAGE: Input = input(
    "counter-unbounded-package.json",
    include_bytes!("../cases/counter-unbounded-package.json"),
);
const COUNTER_UNBOUNDED_V0: Input = input(
    "counter-unbounded-v0.json",
    include_bytes!("../cases/counter-unbounded-v0.json"),
);
/// The Link subject (ADR-028 §15.4): `probability >= 0.95 [ eventually
/// holds(m.delivered) ]` under every scheduler.
const LINK: Input = input(
    "link-unit.native",
    include_bytes!("../cases/link-unit.native"),
);
const LINK_PACKAGE: Input = input(
    "link-package.json",
    include_bytes!("../cases/link-package.json"),
);
const LINK_S0: Input = input("link-s0.json", include_bytes!("../cases/link-s0.json"));

const SERVICE_PACKAGE: Input = input(
    "service-package.json",
    include_bytes!("../cases/service-package.json"),
);
const COUNTER_PACKAGE: Input = input(
    "counter-package.json",
    include_bytes!("../cases/counter-package.json"),
);
const SERVICE_S0: Input = input(
    "service-s0.json",
    include_bytes!("../cases/service-s0.json"),
);

/// The counter snapshots `v0` to `v3`: one counter `c1` with that `value`.
const COUNTER_SNAPSHOTS: &[Input] = &[
    input(
        "counter-v0.json",
        include_bytes!("../cases/counter-v0.json"),
    ),
    input(
        "counter-v1.json",
        include_bytes!("../cases/counter-v1.json"),
    ),
    input(
        "counter-v2.json",
        include_bytes!("../cases/counter-v2.json"),
    ),
    input(
        "counter-v3.json",
        include_bytes!("../cases/counter-v3.json"),
    ),
    input(
        "counter-out-of-range.json",
        include_bytes!("../cases/counter-out-of-range.json"),
    ),
];

/// A three-position finite trace over `v0` to `v2`.
const TRACE_FINITE: Input = input(
    "trace-finite.json",
    include_bytes!("../cases/trace-finite.json"),
);
/// A lasso of the prefix `v0`, `v1` and the loop `v2`, `v3`.
const TRACE_LASSO: Input = input(
    "trace-lasso.json",
    include_bytes!("../cases/trace-lasso.json"),
);
/// A finite trace whose second position is a snapshot FR-106 admission
/// refuses: its `value` is 9, outside `Int[0, 3]`.
const TRACE_OUT_OF_RANGE: Input = input(
    "trace-out-of-range.json",
    include_bytes!("../cases/trace-out-of-range.json"),
);

const SERVICE_POPULATION: PopulationInput = PopulationInput {
    package: "test/service",
    node: "ix://test/service/servers",
    keys: &["s"],
};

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

const TWO: EngineItem = EngineItem::Statistical { claim: "Two" };
const EN1_ITEM: EngineItem = EngineItem::Clause;
/// A clause item with the `unsupported` disposition (FR-281-AC-3).
const UNSUPPORTED_CLAUSE: EngineItem = EngineItem::UnsupportedClause;
const EN5_ITEM: EngineItem = EngineItem::Exact { claim: "Likely" };

const fn service_subject(population: PopulationInput) -> SubjectInput {
    SubjectInput {
        unit: SERVICE_CLAIM,
        packages: &[SERVICE_PACKAGE],
        snapshots: &[SERVICE_S0],
        initial: &[("test", "s0")],
        population,
    }
}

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
/// FR-564-AC-2 and FR-277-AC-1: the `emit.output_bytes` counter of [`COMPILE`]'s
/// package less one. The canonical package is 26_485 bytes, so the limit one
/// below is 26_484. A
/// literal on purpose: it is fixed by an independent measurement (the package
/// bytes read back with `quire_canonical::read` and re-encoded by
/// `quire_canonical::to_vec`, the canonical encoder whose byte meter
/// `emit.output_bytes` bounds, FR-255, FR-277-AC-1), never by the emitter's
/// own output length. When the emitted package changes size the test below
/// names this constant as the single value to re-measure.
const COMPILE_OUTPUT_BYTES_BELOW: u64 = 26_484;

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
            unit: MIXED_WORKLOAD,
            packages: &[MIXED_WORKLOAD_PACKAGE],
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
            FrontEndLimit::OutputBytes(COMPILE_OUTPUT_BYTES_BELOW),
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
        NO_WORK,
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
            subject: service_subject(UNDECLARED_POPULATION),
            item: TWO,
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
            subject: service_subject(SERVICE_POPULATION),
            item: TWO,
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
            subject: service_subject(SERVICE_POPULATION),
            item: TWO,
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
            CaseInput::Monitor(monitor_input(TRACE_FINITE, &["P"])),
            Cancellation::None,
            Category::Incomplete,
            22,
        ),
        NO_WORK,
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
            subject: service_subject(UNDECLARED_POPULATION),
            item: TWO,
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
                    include_bytes!("../cases/counter-step-ctl.native"),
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
