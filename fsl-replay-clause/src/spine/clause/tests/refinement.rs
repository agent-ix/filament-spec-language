// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-861 and TC-862 (FR-341, FR-342): the refinement class of a spine
//! compile result and of a clause-run report. Real compiles and runs use
//! FR-108's ConfigVersion fixtures; the variants and multi-cause vectors a
//! fixture cannot reach are built here. Every expected class is a literal.

use super::frame::{frame_input, object, run};
use super::*;
use crate::spine::clause::ClauseRunReport;
use fsl_replay_spine::spine::ImportRefusal;
use fsl_replay_spine::spine::{
    classify_clause_run, classify_compile, classify_refusal, CompileRefusal, ReachedLimit,
    RefinementClass, RefusalCause, RunRefusal, SuppliedLibrary,
};
use filament_checked::key::DeclarationKey;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use fsl_forms::ClauseTextRefusal;
use fsl_foundation::diagnostic::{LimitExceeded, StageFailure};
use fsl_foundation::{Code, Setting, SettingLimits};
use fsl_package::{EmitRefusal, ImportViewRefusal};
use fsl_semantics::check::Edge;
use fsl_semantics::check::TypeInvariantRefusal;
use fsl_semantics::check::{AssemblyCause, AssemblyError, AssemblyRefusal};
use fsl_semantics::check::{
    CheckCause, DispatchLinkCause, KeyFault, ProtocolAnchorCause, ProtocolReferenceCause,
    SemanticCheckRefusal, TemporalCause,
};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::refusal::MemberPath;

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n";

fn compile(
    unit: &str,
    limits: SpineLimits,
) -> Result<ComposedUnit, crate::composition_fixture::ComposeFailure> {
    compose(
        source(),
        "refinement.native",
        unit.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        limits,
    )
}

fn cause(code: Code, cause: Option<&'static str>) -> RefusalCause {
    RefusalCause {
        code,
        cause,
        limit: None,
    }
}

fn location() -> Location {
    Location::root(Origin::Expression)
}

fn check(causes: Vec<CheckCause>) -> CompileRefusal {
    CompileRefusal::Check {
        refusals: fsl_replay_spine::spine::CheckRefusals::at_first(
            causes
                .into_iter()
                .map(|cause| SemanticCheckRefusal {
                    location: location(),
                    cause: Box::new(cause),
                })
                .collect(),
            None,
        )
        .expect("a check refusal names a cause"),
    }
}

fn ill_typed() -> CheckCause {
    CheckCause::NonBooleanRoot
}

fn invariant() -> CheckCause {
    CheckCause::InternalFault(Box::new(KeyFault::StageFault(
        filament_semantic_value::catalog::InternalFault::new("S3", "refinement-test"),
    )))
}

fn not_yet_implemented() -> CheckCause {
    CheckCause::ProtocolAnchor(Edge::new(ProtocolAnchorCause::Unimplemented {
        name: "Flow".to_owned(),
        construct: "compensate",
        span: fsl_foundation::Span { start: 0, end: 1 },
    }))
}

fn class_of(refusal: &CompileRefusal) -> RefinementClass {
    classify_refusal(refusal).class
}

/// FR-341-AC-1: a ConfigVersion unit that compiles classifies `admitted`.
#[trace("TC-861", "FR-341-AC-1")]
#[test]
fn a_unit_that_compiles_is_admitted() {
    let (unit, packages) = config_version_unit_and_packages();
    let compiled = compose(
        source(),
        "clause-run-config-version.native",
        unit.as_bytes(),
        &packages,
        &DependencyInput::default(),
        SpineLimits::default(),
    );
    let compiled = match compiled {
        Ok(unit) => Ok(unit),
        Err(crate::composition_fixture::ComposeFailure::Compile(refusal)) => Err(refusal),
        Err(failure) => std::panic::panic_any(failure),
    };
    let classified = classify_compile(&compiled);
    assert_eq!(classified.class, RefinementClass::Admitted);
    assert!(classified.causes.is_empty());
}

/// FR-341-AC-2: setup defects classify `tool failure`, whichever cause is
/// first.
#[trace("TC-861", "FR-341-AC-2")]
#[test]
fn a_broken_setup_is_a_tool_failure() {
    // `Profile`: a header profile naming no catalog row.
    let unknown_profile = compile(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"test:unknown-profile\";\n\
         function f using v(): Boolean pure { true }\n",
        SpineLimits::default(),
    );
    let unknown_profile = match unknown_profile {
        Ok(unit) => Ok(unit),
        Err(crate::composition_fixture::ComposeFailure::Compile(refusal)) => Err(refusal),
        Err(failure) => std::panic::panic_any(failure),
    };
    let classified = classify_compile(&unknown_profile);
    assert_eq!(classified.class, RefinementClass::ToolFailure);
    assert_eq!(
        classified.causes,
        [cause(Code::UnknownProfile, Some("unsupported-selection"))]
    );

    // `Intake`: the unit's `model` package is not supplied.
    let (unit, _) = config_version_unit_and_packages();
    let unsupplied = compose(
        source(),
        "clause-run-config-version.native",
        unit.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        SpineLimits::default(),
    );
    let refusal = match unsupplied {
        Err(crate::composition_fixture::ComposeFailure::Compile(refusal)) => *refusal,
        Err(failure) => std::panic::panic_any(failure),
        Ok(_) => panic!("no package is supplied"),
    };
    assert!(matches!(&refusal, CompileRefusal::Intake { .. }));
    assert_eq!(classify_refusal(&refusal).class, RefinementClass::ToolFailure);

    // `DependencyInput`: a library repeating the unit's source owner.
    let library = SuppliedLibrary {
        identity: "test/lib".to_owned(),
        source: source(),
        path: "lib.native".to_owned(),
        bytes: format!("{HEADER}function g using v(): Boolean pure {{ true }}\n").into_bytes(),
    };
    let dependencies = DependencyInput::new([library]).expect("an admissible input");
    let owner_clash = compose(
        source(),
        "refinement.native",
        format!("{HEADER}function f using v(): Boolean pure {{ true }}\n").as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &dependencies,
        SpineLimits::default(),
    );
    let refusal = match owner_clash {
        Err(crate::composition_fixture::ComposeFailure::Compile(refusal)) => *refusal,
        Err(failure) => std::panic::panic_any(failure),
        Ok(_) => panic!("the owner is shared"),
    };
    assert!(matches!(&refusal, CompileRefusal::DependencyInput(_)));
    assert_eq!(classify_refusal(&refusal).class, RefinementClass::ToolFailure);

    // `Import`: a library the input does not hold.
    let missing_import = compile(
        &format!(
            "{HEADER}import \"test/units\" as u;\nfunction f using v(): Boolean pure {{ true }}\n"
        ),
        SpineLimits::default(),
    );
    let refusal = match missing_import {
        Err(crate::composition_fixture::ComposeFailure::Compile(refusal)) => *refusal,
        Err(failure) => std::panic::panic_any(failure),
        Ok(_) => panic!("nothing is supplied"),
    };
    assert!(matches!(&refusal, CompileRefusal::Import { .. }));
    assert_eq!(
        classify_refusal(&refusal).class,
        RefinementClass::ToolFailure
    );

    // A typed refusal cause and a `runtime_invariant` cause, in either order.
    assert_eq!(
        class_of(&check(vec![ill_typed(), invariant()])),
        RefinementClass::ToolFailure
    );
    assert_eq!(
        class_of(&check(vec![invariant(), ill_typed()])),
        RefinementClass::ToolFailure
    );
}

/// FR-341-AC-3: an ill-typed body is `refused` carrying `ill_typed`, and a
/// refusal's later typed cause decides over an earlier unsupported one.
#[trace("TC-861", "FR-341-AC-3")]
#[test]
fn a_typed_refusal_cause_anywhere_is_refused() {
    let ill_typed_body = compile(
        &format!("{HEADER}function f using v(): Boolean pure {{ 1 + true }}\n"),
        SpineLimits::default(),
    );
    let ill_typed_body = match ill_typed_body {
        Ok(unit) => Ok(unit),
        Err(crate::composition_fixture::ComposeFailure::Compile(refusal)) => Err(refusal),
        Err(failure) => std::panic::panic_any(failure),
    };
    let classified = classify_compile(&ill_typed_body);
    assert_eq!(classified.class, RefinementClass::Refused);
    assert_eq!(
        classified.causes.first().map(|c| c.code),
        Some(Code::IllTyped)
    );

    let both = classify_refusal(&check(vec![not_yet_implemented(), ill_typed()]));
    assert_eq!(both.class, RefinementClass::Refused);
    assert_eq!(
        both.causes,
        [
            cause(Code::UnsupportedConstruct, Some("not-yet-implemented")),
            cause(Code::IllTyped, Some("non-boolean-root")),
        ]
    );
}

/// FR-341, FR-091-AC-43: a malformed `UUID("...")` literal is a typed
/// `ill_typed`/`type-mismatch` refusal of the unit's content, so it classifies
/// `refused`, carries no limit and is no `incomplete` or `unsupported` class.
#[trace("TC-861", "FR-341-AC-3")]
#[test]
fn a_malformed_uuid_literal_is_a_refusal_of_the_content() {
    let refusal = check(vec![CheckCause::MalformedUuidLiteral {
        argument: "00112233-4455-6677-8899-AABBCCDDEEFF".to_owned(),
    }]);
    let classified = classify_refusal(&refusal);
    assert_eq!(classified.class, RefinementClass::Refused);
    assert_eq!(
        classified.causes,
        [cause(Code::IllTyped, Some("type-mismatch"))]
    );
    assert!(classified.limits().is_empty());
}

/// FR-341-AC-4: a reached stage limit is `incomplete`, naming the limit and
/// its value.
#[trace("TC-861", "FR-341-AC-4")]
#[test]
fn a_reached_limit_is_incomplete_naming_the_limit() {
    let unit = format!("{HEADER}function f using v(): Boolean pure {{ true }}\n");

    let mut limits = SpineLimits::default();
    assert!(limits.set_bound(Setting::S1Nodes, 1));
    let source_stage = match compile(&unit, limits) {
        Ok(unit) => classify_compile(&Ok::<_, Box<CompileRefusal>>(unit)),
        Err(crate::composition_fixture::ComposeFailure::Compile(refusal)) => {
            classify_refusal(&refusal)
        }
        Err(failure) => std::panic::panic_any(failure),
    };
    assert_eq!(source_stage.class, RefinementClass::Incomplete);
    assert_eq!(
        source_stage.limits(),
        [ReachedLimit {
            name: "s1.nodes",
            bound: 1
        }]
    );

    let mut limits = SpineLimits::default();
    assert!(limits.set_bound(Setting::S3Nodes, 1));
    let check_result = compile(
        &format!(
            "{HEADER}function g using v(): Boolean pure {{ true }}\n\
             function f using v(): Boolean pure {{ not not true }}\n"
        ),
        limits,
    );
    let check_stage = match check_result {
        Ok(unit) => classify_compile(&Ok::<_, Box<CompileRefusal>>(unit)),
        Err(crate::composition_fixture::ComposeFailure::Compile(refusal)) => {
            classify_refusal(&refusal)
        }
        Err(failure) => std::panic::panic_any(failure),
    };
    assert_eq!(check_stage.class, RefinementClass::Incomplete);
    assert_eq!(
        check_stage.limits(),
        [ReachedLimit {
            name: "s3.nodes",
            bound: 1
        }]
    );
}

/// FR-341-AC-5: a construct the build does not implement, an omitting
/// emission and an unsupported projection each classify `unsupported`.
#[trace("TC-861", "FR-341-AC-5")]
#[test]
fn an_implementation_gap_is_unsupported() {
    assert_eq!(
        class_of(&check(vec![not_yet_implemented()])),
        RefinementClass::Unsupported
    );
    assert_eq!(
        class_of(&CompileRefusal::Omitted(Vec::new())),
        RefinementClass::Unsupported
    );
    let projection = CompileRefusal::Emit(
        EmitRefusal::NothingToEmit {
            omitted: Vec::new(),
        },
        None,
    );
    assert_eq!(
        projection.causes(),
        [cause(Code::UnsupportedProjection, None)]
    );
    assert_eq!(class_of(&projection), RefinementClass::Unsupported);
}

/// FR-341-AC-5 over the refinement features (FR-135-AC-5, FR-135-AC-9,
/// FR-147-AC-7): a refinement refused for a feature the build has not built
/// classifies `unsupported`, and a defect of the internal list, which is a
/// typed refusal of the input, classifies `refused`.
#[trace("TC-861", "FR-341-AC-5")]
#[test]
fn an_unbuilt_refinement_feature_is_unsupported_and_a_list_defect_is_refused() {
    use fsl_semantics::check::{
        ListDefect, ListDefectKind, RefinementCause, RefinementRefusal, UnsupportedFeature,
    };
    let refinement = |cause| {
        CheckCause::Refinement(Edge::new(RefinementRefusal {
            refinement: "CasTwice".to_owned(),
            span: fsl_foundation::Span { start: 0, end: 1 },
            cause,
        }))
    };
    for feature in [
        UnsupportedFeature::ProtocolAbstractSide,
        UnsupportedFeature::RefinementInternalList,
    ] {
        let refusal = check(vec![refinement(RefinementCause::Unsupported {
            feature,
            profile: "filament.temporal.infinite-trace/v1".to_owned(),
        })]);
        assert_eq!(
            class_of(&refusal),
            RefinementClass::Unsupported,
            "{feature:?}"
        );
    }
    let defect = check(vec![refinement(RefinementCause::InternalList(
        ListDefect {
            kind: ListDefectKind::Missing,
            pointer: "/0/internal/0".to_owned(),
            first: None,
        },
    ))]);
    assert_eq!(class_of(&defect), RefinementClass::Refused);
}

/// FR-341-AC-5, AC-6, AC-3: a `temporal` clause that checks but that no
/// emission writes yet is `unsupported_construct`/`not-yet-implemented` and
/// classifies `unsupported`; a profile that does not admit an operator's
/// interval form is `unsupported_construct`/`expression-form`, `prohibited`;
/// a wrong profile selection, an inverted interval and an unresolved
/// parameter type are typed refusals, `refused`. None names a limit.
#[trace("TC-861", "FR-341-AC-5", "FR-341-AC-6", "FR-341-AC-3")]
#[test]
fn each_temporal_clause_refusal_has_its_class() {
    let span = fsl_foundation::Span { start: 0, end: 1 };
    let temporal = |cause| check(vec![CheckCause::Temporal(Edge::new(cause))]);
    let cases = [
        (
            TemporalCause::NotEmitted {
                name: "C".into(),
                span,
            },
            RefinementClass::Unsupported,
            cause(Code::UnsupportedConstruct, Some("not-yet-implemented")),
        ),
        (
            TemporalCause::MissingInterval { span },
            RefinementClass::Prohibited,
            cause(Code::UnsupportedConstruct, Some("expression-form")),
        ),
        (
            TemporalCause::OpenInterval { span },
            RefinementClass::Prohibited,
            cause(Code::UnsupportedConstruct, Some("expression-form")),
        ),
        (
            TemporalCause::ProfileSelection {
                alias: "v".to_owned(),
                selected: Vec::new(),
                found: Vec::new(),
                span,
            },
            RefinementClass::Refused,
            cause(Code::UnknownProfile, Some("unsupported-selection")),
        ),
        (
            TemporalCause::InvertedInterval {
                lower: 5,
                upper: 3,
                span,
            },
            RefinementClass::Refused,
            cause(Code::IllTyped, Some("type-mismatch")),
        ),
        (
            TemporalCause::ParameterType {
                parameter: "c".into(),
                fault: fsl_semantics::check::TypeFormFault::MissingName("T".into()),
                span,
            },
            RefinementClass::Refused,
            cause(Code::MissingDeclaration, Some("missing-name")),
        ),
    ];
    for (temporal_cause, class, expected) in cases {
        let refusal = temporal(temporal_cause);
        let classified = classify_refusal(&refusal);
        assert_eq!(classified.class, class, "{refusal:?}");
        assert_eq!(classified.causes, [expected], "{refusal:?}");
        assert!(classified.limits().is_empty(), "{refusal:?}");
    }
}

/// FR-341-AC-6: a refusal whose every cause is a profile-prohibited form
/// classifies `prohibited`.
#[trace("TC-861", "FR-341-AC-6")]
#[test]
fn a_prohibited_form_is_prohibited() {
    let refusal = check(vec![CheckCause::ProfileProhibitedOperator(
        fsl_forms::BinaryOperator::Divide,
    )]);
    let classified = classify_refusal(&refusal);
    assert_eq!(classified.class, RefinementClass::Prohibited);
    assert_eq!(
        classified.causes,
        [cause(Code::UnsupportedConstruct, Some("expression-form"))]
    );
}

/// FR-341-AC-6: a protocol that names a construct whose node is not written
/// yet is `unsupported`, not `prohibited`: the form is admitted, the node is
/// pending.
#[trace("TC-861", "FR-341-AC-6")]
#[test]
fn a_protocol_with_an_attempt_is_unsupported_until_its_attempt_nodes_are_keyed() {
    let refusal = check(vec![CheckCause::ProtocolReference(Box::new(
        ProtocolReferenceCause::NotEmitted {
            construct: fsl_semantics::check::ProtocolConstruct::ReferenceToAttemptProtocol,
        },
    ))]);
    let classified = classify_refusal(&refusal);
    assert_eq!(classified.class, RefinementClass::Unsupported);
    assert_eq!(
        classified.causes,
        [cause(
            Code::UnsupportedConstruct,
            Some("not-yet-implemented")
        )]
    );
}

/// FR-341: the all-causes accessor yields every entry of a vector refusal in
/// order, and one cause for every other variant.
#[trace("TC-861", "FR-341-AC-3")]
#[test]
fn the_accessor_yields_every_cause_in_order() {
    let refusal = check(vec![invariant(), ill_typed(), not_yet_implemented()]);
    let codes: Vec<Code> = refusal.causes().iter().map(|cause| cause.code).collect();
    assert_eq!(
        codes,
        [
            Code::RuntimeInvariant,
            Code::IllTyped,
            Code::UnsupportedConstruct
        ]
    );
    assert_eq!(
        CompileRefusal::Omitted(Vec::new()).causes().len(),
        1,
        "a non-vector variant has one cause"
    );
}

pub(super) fn current_report(clause: &str, root: i64, child: i64) -> ClauseRunReport {
    let label = config_version_document_ref("current-snap");
    let bytes = config_version_snapshot(&label, root, Some(child));
    let selection = config_version_current_selection(clause, label, "child");
    let mut request = config_version_request(ClauseRunSelection::Clause(selection));
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    run_clause(request).expect("a well-formed request always reports")
}

fn assert_run(
    report: &ClauseRunReport,
    class: RefinementClass,
    stage: ClauseRunStage,
) -> fsl_replay_spine::spine::RunClassification {
    let classified = classify_clause_run(report);
    assert_eq!(
        (classified.classification.class, classified.stage),
        (class, stage),
        "{:?}",
        report.disposition
    );
    classified
}

/// FR-342-AC-1: the evaluated verdicts classify at stage `evaluate`.
#[trace("TC-862", "FR-342-AC-1")]
#[test]
fn evaluated_verdicts_classify_at_evaluate() {
    use RefinementClass::{Admitted, Refused};
    assert_run(
        &current_report("ParentOrder", 1, 2),
        Admitted,
        ClauseRunStage::Evaluate,
    );
    assert_run(
        &current_report("ParentOrder", 3, 2),
        Refused,
        ClauseRunStage::Evaluate,
    );
    let forbidden_parent_change = run(frame_input(
        config_version_request,
        "attemptUpdate",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 2, None)],
        |_| {},
    ));
    let classified = assert_run(&forbidden_parent_change, Refused, ClauseRunStage::Evaluate);
    assert_eq!(
        classified.classification.causes,
        [cause(Code::FrameViolation, Some("unauthorized-change"))]
    );
}

/// FR-342-AC-2: select and admit refusals classify at their own stage.
#[trace("TC-862", "FR-342-AC-2")]
#[test]
fn select_and_admit_refusals_classify_at_their_stage() {
    use RefinementClass::{Absent, Refused};
    assert_run(
        &current_report("Absent", 1, 2),
        Absent,
        ClauseRunStage::Select,
    );

    let integer_function = run_clause(config_version_function_request(
        "n",
        vec![ClauseArgument {
            parameter: "a".to_owned(),
            value: config_version_reference("child"),
        }],
    ))
    .unwrap();
    assert_run(&integer_function, Refused, ClauseRunStage::Select);

    let unknown_parameter = run_clause(config_version_function_request(
        "sameIdentity",
        vec![ClauseArgument {
            parameter: "c".to_owned(),
            value: config_version_reference("child"),
        }],
    ))
    .unwrap();
    assert_run(&unknown_parameter, Refused, ClauseRunStage::Admit);
}

/// FR-342-AC-4: dispositions the gate never produces classify `tool failure`.
#[trace("TC-862", "FR-342-AC-4")]
#[test]
fn dispositions_the_gate_never_produces_are_tool_failures() {
    let fault = || filament_semantic_value::catalog::InternalFault::new("test", "refinement-test");
    let dispositions = [
        ClauseDisposition::UnknownLanguage {
            language: "ix:other".to_owned(),
        },
        ClauseDisposition::Admit(fsl_semantics::model::observation::AdmissionFailure::Fault(
            fault(),
        )),
        ClauseDisposition::EvaluateFault(fault()),
    ];
    for disposition in dispositions {
        let report = ClauseRunReport {
            binding: None,
            usage: Default::default(),
            basis: fsl_replay_base::proof_result::SettlementBasis::Unavailable,
            witness: None,
            state_clause_counterexample: None,
            frame_field_values: None,
            consequent_source_events: Default::default(),
            finite_window: None,
            counterexample: None,
            decisive: None,
            authenticated_temporal_selection: None,
            refused_at: None,
            ledger: None,
            disposition,
        };
        assert_eq!(
            classify_clause_run(&report).classification.class,
            RefinementClass::ToolFailure,
            "{:?}",
            report.disposition
        );
    }
}

/// FR-342-AC-5: a run whose compile refuses classifies at stage `compile`
/// with exactly the class FR-341 gives its refusal.
#[trace("TC-862", "FR-342-AC-5")]
#[test]
fn a_compile_refusal_classifies_as_fr_341_does() {
    let mut request = request(ClauseRunSelection::Function {
        name: "seven".to_owned(),
        arguments: Vec::new(),
        snapshot: config_version_document_ref("snap"),
        snapshot_path: None,
    });
    request.packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let report = run_clause(request).unwrap();
    let classified = assert_run(
        &report,
        RefinementClass::ToolFailure,
        ClauseRunStage::Compile,
    );
    let ClauseDisposition::Compile(refusal) = &report.disposition else {
        panic!("expected a compile refusal, got {:?}", report.disposition);
    };
    assert_eq!(classified.classification, classify_refusal(refusal));
}

/// FR-341-AC-4: an assembly type-environment ceiling is `incomplete`, naming
/// the limit and its value.
#[trace("TC-861", "FR-341-AC-4")]
#[test]
fn an_assembly_type_limit_is_incomplete_naming_the_limit() {
    let refusal = CompileRefusal::Assembly {
        refusal: fsl_replay_base::outcome::front_end_refusal::LocatedAssemblyRefusal::new(
            AssemblyRefusal::new(fsl_foundation::NonEmptyVec::new(
                AssemblyError {
                    cause: AssemblyCause::TypeLimit(LimitExceeded::new(
                        Setting::EnvironmentWorkUnits,
                        1,
                        2,
                    )),
                    span: fsl_foundation::Span { start: 0, end: 1 },
                },
                [],
            )),
            |_| None,
        ),
    };
    let classified = classify_refusal(&refusal);
    assert_eq!(classified.class, RefinementClass::Incomplete);
    assert_eq!(
        classified.limits(),
        [ReachedLimit {
            name: "environment.work_units",
            bound: 1
        }]
    );
}

/// FR-341-AC-3 (FR-380): the two refusals of a `bound` declaration that name
/// a catalog code are typed refusals of the unit's content, so each
/// classifies `refused`, carries its code and no limit.
#[trace("TC-861", "FR-341-AC-3")]
#[test]
fn a_population_bound_refusal_is_a_typed_refusal_of_the_content() {
    let span = fsl_foundation::Span { start: 0, end: 1 };
    for (assembly_cause, code, catalog_cause) in [
        (
            AssemblyCause::UnresolvedPopulationBound {
                name: "nothing".to_owned(),
            },
            Code::MissingDeclaration,
            "missing-name",
        ),
        (
            AssemblyCause::AmbiguousPopulationBound {
                name: "OrdersBound".to_owned(),
                spans: vec![span, span],
            },
            Code::AmbiguousDeclaration,
            "ambiguous-name",
        ),
    ] {
        let refusal = CompileRefusal::Assembly {
            refusal: fsl_replay_base::outcome::front_end_refusal::LocatedAssemblyRefusal::new(
                AssemblyRefusal::new(fsl_foundation::NonEmptyVec::new(
                    AssemblyError {
                        cause: assembly_cause,
                        span,
                    },
                    [],
                )),
                |_| None,
            ),
        };
        let classified = classify_refusal(&refusal);
        assert_eq!(classified.class, RefinementClass::Refused);
        assert_eq!(classified.causes, [cause(code, Some(catalog_cause))]);
        assert!(classified.limits().is_empty());
    }
}

/// FR-341-AC-4: a type-admission ceiling reached in the check stage is
/// `incomplete`, naming the limit and its value; a type-admission refusal that
/// reached no limit names none.
#[trace("TC-861", "FR-341-AC-4")]
#[test]
fn a_check_type_admission_limit_is_incomplete_naming_the_limit() {
    let limited = check(vec![CheckCause::TypeAdmission {
        code: Code::StageLimitExceeded,
        cause: "type-limit",
        limit: Some(Box::new(LimitExceeded::new(
            Setting::EnvironmentWorkUnits,
            1,
            2,
        ))),
    }]);
    let classified = classify_refusal(&limited);
    assert_eq!(classified.class, RefinementClass::Incomplete);
    assert_eq!(
        classified.causes,
        [RefusalCause {
            code: Code::StageLimitExceeded,
            cause: Some("type-limit"),
            limit: Some(ReachedLimit {
                name: "environment.work_units",
                bound: 1
            }),
        }]
    );
    assert_eq!(
        classified.limits(),
        [ReachedLimit {
            name: "environment.work_units",
            bound: 1
        }]
    );

    let refused = check(vec![CheckCause::TypeAdmission {
        code: Code::IllTyped,
        cause: "type-mismatch",
        limit: None,
    }]);
    let classified = classify_refusal(&refused);
    assert_eq!(classified.class, RefinementClass::Refused);
    assert_eq!(classified.causes[0].limit, None);
    assert!(classified.limits().is_empty());
}

/// FR-342-AC-3: a clause run whose compile reaches a type-admission ceiling
/// classifies `incomplete` at `compile`, naming the limit and its value.
#[trace("TC-862", "FR-342-AC-3")]
#[test]
fn a_clause_run_compile_type_admission_limit_names_the_limit() {
    let report = ClauseRunReport {
        binding: None,
        usage: Default::default(),
        basis: fsl_replay_base::proof_result::SettlementBasis::Unavailable,
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        consequent_source_events: Default::default(),
        finite_window: None,
        counterexample: None,
        decisive: None,
        authenticated_temporal_selection: None,
        refused_at: None,
        ledger: None,
        disposition: ClauseDisposition::Compile(Box::new(check(vec![CheckCause::TypeAdmission {
            code: Code::StageLimitExceeded,
            cause: "type-limit",
            limit: Some(Box::new(LimitExceeded::new(
                Setting::EnvironmentAncestorSteps,
                3,
                4,
            ))),
        }]))),
    };
    let classified = assert_run(
        &report,
        RefinementClass::Incomplete,
        ClauseRunStage::Compile,
    );
    assert_eq!(
        classified.classification.limits(),
        [ReachedLimit {
            name: "environment.ancestor_steps",
            bound: 3
        }]
    );
}

/// FR-341 rule 4: an import whose I2 read reached an `i2.*` ceiling is
/// `incomplete`, naming the limit, not a broken setup.
#[trace("TC-861", "FR-341-AC-4")]
#[test]
fn an_import_read_ceiling_is_incomplete_naming_the_limit() {
    let identity = LibraryName::new("test/units").expect("a library identity");
    let refusal = CompileRefusal::Import {
        refusal: ImportRefusal::View {
            identity: identity.clone(),
            refusal: Box::new(ImportViewRefusal::Read {
                package: identity,
                refusal: Box::new(StageFailure::Limit(LimitExceeded::new(
                    Setting::I2Nodes,
                    1,
                    2,
                ))),
            }),
        },
        region: None,
    };
    let classified = classify_refusal(&refusal);
    assert_eq!(classified.class, RefinementClass::Incomplete);
    assert_eq!(
        classified.limits(),
        [ReachedLimit {
            name: "i2.nodes",
            bound: 1
        }]
    );
}

/// A one-object `current` snapshot for `ParentOrder`: `child` at version 2
/// naming `parent_key`, in a population that is `complete` or not.
fn child_snapshot_report(identity: &str, complete: bool, parent_key: &str) -> ClauseRunReport {
    let label = config_version_document_ref(identity);
    let population = config_version_population_identity();
    let value = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {
            "authority": label.authority, "identity": label.identity,
        },
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {
            "identity": CONFIG_VERSION_PACKAGE_IDENTITY,
        },
        "populations": [{
            "population": population,
            "complete": complete,
            "objects": [{
                "key": "child", "type": config_version_type(),
                "fields": {
                    "versionNumber": {"integer": "2"},
                    "parent": {"present": {"reference": {"population": population, "key": parent_key}}},
                },
            }],
        }],
    });
    let bytes = value.to_string().into_bytes();
    let selection = config_version_current_selection("ParentOrder", label, "child");
    let mut request = config_version_request(ClauseRunSelection::Clause(selection));
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    run_clause(request).unwrap()
}

/// FR-342-AC-2: a dangling parent refuses at `admit`.
#[trace("TC-862", "FR-342-AC-2")]
#[test]
fn a_dangling_parent_is_refused_at_admit() {
    let report = child_snapshot_report("dangling-parent", true, "ghost");
    let classified = assert_run(&report, RefinementClass::Refused, ClauseRunStage::Admit);
    assert_eq!(
        classified.classification.causes.first().map(|c| c.code),
        Some(Code::DanglingReference)
    );
}

/// FR-342-AC-3: an incomplete population is `incomplete` at `admit`, naming
/// its cause; the cause carries no numeric limit.
#[trace("TC-862", "FR-342-AC-3")]
#[test]
fn an_incomplete_population_is_incomplete_at_admit() {
    let report = child_snapshot_report("incomplete-population", false, "root");
    let classified = assert_run(&report, RefinementClass::Incomplete, ClauseRunStage::Admit);
    assert_eq!(
        classified.classification.causes,
        [cause(Code::IncompletePopulation, Some("incomplete-scope"))]
    );
    assert!(classified.classification.limits().is_empty());
}

/// A cancelled argument admission establishes no refinement verdict.
#[trace("TC-862", "FR-342-AC-3")]
#[test]
fn a_cancelled_argument_refusal_is_incomplete_at_admit() {
    let mut report = ClauseRunReport {
        binding: None,
        usage: Default::default(),
        basis: fsl_replay_base::proof_result::SettlementBasis::Unavailable,
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        consequent_source_events: Default::default(),
        finite_window: None,
        counterexample: None,
        decisive: None,
        authenticated_temporal_selection: None,
        refused_at: None,
        ledger: None,
        disposition: ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::Cancelled(
            filament_exact::CancelCause::Requested,
        ))),
    };
    for (source, label) in [
        (filament_exact::CancelCause::Requested, "requested"),
        (filament_exact::CancelCause::Deadline, "deadline"),
    ] {
        report.disposition =
            ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::Cancelled(source)));
        let classified = assert_run(&report, RefinementClass::Incomplete, ClauseRunStage::Admit);
        assert_eq!(
            classified.classification.causes,
            [cause(Code::Cancelled, Some(label))]
        );
    }
}

/// FR-341 rules 3 and 4: the caller's model budget denied at S3 is
/// `incomplete` naming its limit, as at I1, never `refused`.
#[trace("TC-861", "FR-341-AC-4")]
#[test]
fn a_model_budget_denial_at_s3_is_incomplete_naming_the_limit() {
    let incomplete = fsl_semantics::model::accounting::NormalizationIncomplete {
        limit_kind: fsl_semantics::model::accounting::NormalizationLimitKind::WorkUnits,
        limit: 7,
        consumed: 7,
        next_charge: 1,
        charge_point: fsl_semantics::model::accounting::NormalizationChargePoint::NormalizeRecord,
    };
    let denial = incomplete.denial();
    let expected = ReachedLimit {
        name: denial.setting().name(),
        bound: 7,
    };

    let model = classify_refusal(&check(vec![CheckCause::ModelIncomplete(incomplete)]));
    assert_eq!(model.class, RefinementClass::Incomplete);
    assert_eq!(model.limits(), [expected]);

    let dispatch = classify_refusal(&check(vec![CheckCause::DispatchLink(Box::new(
        DispatchLinkCause {
            operation: filament_checked::key::DeclarationKey {
                package: "test/orders".to_owned(),
                node: "op".to_owned(),
            },
            code: Code::ResourceExhausted,
            catalog: filament_semantic_value::catalog::CatalogCode::new(
                "resource_exhausted",
                "insufficient-next-charge",
            ),
            denial: Some(denial),
            subtype: None,
        },
    ))]));
    assert_eq!(dispatch.class, RefinementClass::Incomplete);
    assert_eq!(dispatch.limits(), [expected]);
}

fn invariant_clause() -> DeclarationKey {
    DeclarationKey::fixture("ix://test/orders/Order/Cap")
}

fn in_type_invariant(cause: CheckCause) -> CheckCause {
    CheckCause::TypeInvariant(Edge::new(TypeInvariantRefusal {
        clause: invariant_clause(),
        position: 0,
        cause,
    }))
}

/// FR-341-AC-3: a type-level invariant clause that does not parse is content
/// refused with the code of its parse failure, as an operation clause is.
#[trace("TC-861", "FR-341-AC-3")]
#[test]
fn a_type_invariant_clause_that_does_not_parse_is_refused() {
    let refusal = CompileRefusal::TypeInvariant {
        clause: invariant_clause(),
        member: MemberPath::type_definition().name("clauses").index(0),
        failure: ClauseTextRefusal::NotOneExpression,
    };
    assert_eq!(refusal.causes(), [cause(Code::InvalidSyntax, None)]);
    assert_eq!(class_of(&refusal), RefinementClass::Refused);
}

/// FR-341-AC-3: a type invariant's check refusal classifies as the cause it
/// wraps: a typed refusal is `refused`.
#[trace("TC-861", "FR-341-AC-3")]
#[test]
fn a_wrapped_type_invariant_cause_classifies_as_the_cause_it_wraps() {
    let refusal = check(vec![in_type_invariant(ill_typed())]);
    let classified = classify_refusal(&refusal);
    assert_eq!(classified.class, RefinementClass::Refused);
    assert_eq!(
        classified.causes,
        [cause(Code::IllTyped, Some("non-boolean-root"))]
    );
}

/// FR-341-AC-6: an object read in a record or event invariant is
/// `unsupported_construct`/`expression-form`, so it classifies `prohibited`.
#[trace("TC-861", "FR-341-AC-6")]
#[test]
fn an_object_read_in_a_value_invariant_is_prohibited() {
    let refusal = check(vec![in_type_invariant(
        CheckCause::ObjectReadInValueInvariant,
    )]);
    let classified = classify_refusal(&refusal);
    assert_eq!(classified.class, RefinementClass::Prohibited);
    assert_eq!(
        classified.causes,
        [cause(Code::UnsupportedConstruct, Some("expression-form"))]
    );
    assert!(classified.limits().is_empty());
}
