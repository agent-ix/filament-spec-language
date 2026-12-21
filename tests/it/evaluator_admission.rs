// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-402 case encoding, dependency admission and refusal behavior.

use std::fs;

use filament_eval_corpus::{
    AdmissionCode, Bundle, CaseAdmission, CaseEvaluator, CaseMembers, CaseRecord, Dependency,
    PackageId, Source,
};
use ix_trace_rs::trace;

use super::evaluator_harness::admission::{compile, source, StdAdmission};
use super::evaluator_harness::bundle_bytes;
use super::evaluator_harness::fixed_records;
use super::evaluator_harness::runner::{run_bundles, AdmittedSet, RunFailure};

fn count_case() -> CaseRecord {
    fixed_records()
        .into_iter()
        .find(|case| case.case_id() == "fr402/count-3")
        .expect("the fixed corpus contains count(3)")
}

fn write_bundle(directory: &std::path::Path, records: &[CaseRecord]) {
    fs::write(directory.join("cases.jsonl"), bundle_bytes(records)).expect("write the case bundle");
}

fn refuses_before_evaluation(case: &CaseRecord) -> filament_eval_corpus::AdmissionRefusal {
    let directory = tempfile::tempdir().expect("a scratch bundle directory");
    write_bundle(directory.path(), std::slice::from_ref(case));
    let result = run_bundles(&[("invalid", directory.path())], &never_evaluate);
    match result {
        Err(RunFailure::Admission(refusal)) => refusal,
        Err(RunFailure::Load(refusal)) => panic!("case failed to load instead: {refusal:?}"),
        Ok(_) => panic!("the case must fail admission before evaluation"),
    }
}

fn never_evaluate<'a>(_: &'a AdmittedSet) -> Box<dyn CaseEvaluator + 'a> {
    panic!("an inadmissible case reached evaluation")
}

fn case_record(
    case_id: &str,
    source: Source,
    dependencies: Vec<Dependency>,
    package_id: PackageId,
    function: &str,
    arguments: Vec<serde_json::Value>,
) -> CaseRecord {
    CaseRecord::new(CaseMembers {
        case_id: case_id.to_owned(),
        source,
        dependencies,
        package_id,
        function: function.to_owned(),
        arguments,
        object_environment: None,
        limits: Default::default(),
        generated_bodies: Vec::new(),
        expected: None,
    })
}

fn compile_code(source: &Source, dependencies: &[Dependency]) -> String {
    let refusal = match compile(source, dependencies) {
        Ok(_) => panic!("the malformed source must fail compilation"),
        Err(super::evaluator_harness::admission::CompileFailure::Refused(refusal)) => refusal,
        Err(refusal) => panic!("the malformed source stopped outside catalog refusal: {refusal:?}"),
    };
    refusal
}

#[test]
#[trace("FR-402-AC-2")]
fn canonical_count_record_loads_and_std_admission_uses_package_identity() {
    let case = count_case();
    let line = case.line().expect("the canonical case line");
    assert!(line.ends_with(b"\n"));

    let directory = tempfile::tempdir().expect("a scratch bundle directory");
    fs::write(directory.path().join("cases.jsonl"), &line).expect("write the case line");
    let bundle = Bundle::load("count", directory.path()).expect("load the canonical line");
    assert_eq!(bundle.cases, vec![case.clone()]);
    StdAdmission
        .admit("count", &case)
        .expect("the std adapter admits count(3)");

    let mut wrong_authority = case.members().clone();
    wrong_authority.source.identity.authority = "other-authority".to_owned();
    let Err(refusal) = StdAdmission.admit("count", &CaseRecord::new(wrong_authority)) else {
        panic!("a changed authority must refuse");
    };
    assert_eq!(refusal.code, AdmissionCode::PackageMismatch);
    assert_eq!(refusal.pointer, "/package_id");

    let mut wrong_identity = case.members().clone();
    wrong_identity.source.identity.identity = "other/identity".to_owned();
    let Err(refusal) = StdAdmission.admit("count", &CaseRecord::new(wrong_identity)) else {
        panic!("a changed identity must refuse");
    };
    assert_eq!(refusal.code, AdmissionCode::PackageMismatch);
    assert_eq!(refusal.pointer, "/package_id");

    let mut revised = case.members().clone();
    revised.source.identity.revision = "1".to_owned();
    StdAdmission
        .admit("count", &CaseRecord::new(revised))
        .expect("a revision label does not change package identity");
}

#[test]
#[trace("FR-402-AC-3")]
fn imported_library_admits_and_missing_or_unsorted_dependencies_refuse() {
    const HEADER: &str =
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";
    let library = source(
        "agent-ix",
        "test:arithmetic",
        "arithmetic.native",
        &format!("{HEADER}function inc using v(x: Integer): Integer pure {{ x + 1 }}\n"),
    );
    let dependency = Dependency {
        identity: "test/arithmetic".to_owned(),
        source: library,
    };
    let unit = source(
        "agent-ix",
        "test:consumer",
        "consumer.native",
        &format!(
            "{HEADER}import \"test/arithmetic\" as A;\nfunction apply using v(): Integer pure {{ A::inc(2) }}\n"
        ),
    );
    let dependencies = vec![dependency.clone()];
    let package_id = compile(&unit, &dependencies)
        .expect("the consumer compiles with its library")
        .package_id;
    let valid = case_record(
        "fr402/imported-library",
        unit,
        dependencies,
        package_id,
        "apply",
        Vec::new(),
    );
    let directory = tempfile::tempdir().expect("a scratch bundle directory");
    write_bundle(directory.path(), std::slice::from_ref(&valid));
    let bundle = Bundle::load("valid", directory.path()).expect("the library case loads");
    StdAdmission
        .admit("valid", &bundle.cases[0])
        .expect("the supplied library admits");

    let mut missing = valid.members().clone();
    missing.dependencies.clear();
    let missing_import = compile_code(&missing.source, &missing.dependencies);
    assert_eq!(missing_import, "missing_import");
    let refusal = refuses_before_evaluation(&CaseRecord::new(missing));
    assert_eq!(refusal.code, AdmissionCode::CompileRefused);
    assert_eq!(refusal.pointer, "/source");
    assert_eq!(
        refusal.catalog_code.as_deref(),
        Some(missing_import.as_str())
    );

    let mut unsorted = valid.members().clone();
    unsorted.dependencies = vec![
        Dependency {
            identity: "test/z".to_owned(),
            source: source("agent-ix", "test:z", "z.native", HEADER),
        },
        Dependency {
            identity: "test/a".to_owned(),
            source: source("agent-ix", "test:a", "a.native", HEADER),
        },
    ];
    let out_of_order = CaseRecord::new(unsorted);
    let directory = tempfile::tempdir().expect("a scratch bundle directory");
    write_bundle(directory.path(), std::slice::from_ref(&out_of_order));
    let refusal = Bundle::load("unsorted", directory.path())
        .expect_err("dependencies out of identity order refuse at load");
    assert_eq!(
        refusal.code,
        filament_eval_corpus::LoadCode::DependencyOrder
    );
}

#[test]
#[trace("FR-402-AC-5")]
fn std_admission_refuses_invalid_cases_before_any_case_is_evaluated() {
    let base = count_case();
    let mut cases = Vec::new();

    let mut malformed_source = base.members().clone();
    malformed_source.source.text = "not valid FSL".to_owned();
    let malformed_catalog = compile_code(&malformed_source.source, &malformed_source.dependencies);
    cases.push((
        "source",
        CaseRecord::new(malformed_source),
        AdmissionCode::CompileRefused,
        "/source",
        Some(malformed_catalog),
    ));

    let mut version = base.members().clone();
    let first = version.package_id.version.remove(0);
    version
        .package_id
        .version
        .insert(0, if first == 'x' { 'y' } else { 'x' });
    cases.push((
        "version",
        CaseRecord::new(version),
        AdmissionCode::PackageMismatch,
        "/package_id",
        None,
    ));

    let mut function = base.members().clone();
    function.function = "nope".to_owned();
    cases.push((
        "function",
        CaseRecord::new(function),
        AdmissionCode::UnknownFunction,
        "/function",
        None,
    ));

    let mut body = base.members().clone();
    body.generated_bodies = vec!["nope".to_owned()];
    cases.push((
        "generated body",
        CaseRecord::new(body),
        AdmissionCode::UnknownGeneratedBody,
        "/generated_bodies/0",
        None,
    ));

    let mut argument = base.members().clone();
    argument.arguments = vec![serde_json::json!({"nope": 1})];
    cases.push((
        "argument",
        CaseRecord::new(argument),
        AdmissionCode::MalformedArgument,
        "/arguments/0",
        None,
    ));

    for (name, case, code, pointer, catalog_code) in cases {
        let refusal = refuses_before_evaluation(&case);
        assert_eq!(refusal.bundle, "invalid", "{name}");
        assert_eq!(refusal.case_id, case.case_id(), "{name}");
        assert_eq!(refusal.code, code, "{name}");
        assert_eq!(refusal.pointer, pointer, "{name}");
        assert_eq!(refusal.catalog_code, catalog_code, "{name}");
    }
}

#[test]
#[trace("FR-402-AC-5")]
fn later_invalid_case_refuses_before_evaluator_construction() {
    let valid = count_case();
    let mut invalid_members = valid.members().clone();
    invalid_members.case_id = "fr402/count-invalid-later".to_owned();
    invalid_members.function = "nope".to_owned();
    let invalid = CaseRecord::new(invalid_members);

    let directory = tempfile::tempdir().expect("a scratch bundle directory");
    write_bundle(directory.path(), &[valid, invalid.clone()]);
    let result = run_bundles(&[("atomic", directory.path())], &never_evaluate);
    let Err(RunFailure::Admission(refusal)) = result else {
        panic!("the later invalid record must refuse admission before evaluation");
    };
    assert_eq!(refusal.bundle, "atomic");
    assert_eq!(refusal.case_id, invalid.case_id());
    assert_eq!(refusal.code, AdmissionCode::UnknownFunction);
    assert_eq!(refusal.pointer, "/function");
}
