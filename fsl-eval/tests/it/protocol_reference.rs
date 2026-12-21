// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-308: the value of a protocol reference is the value of the protocol
//! clause it names, and no stage evaluates a protocol clause, so evaluating a
//! function whose body is a reference refuses, typed, with a catalog cause.

use crate::support::route;
use filament_eval::{CallFailure, Evaluation, ExecutionBackendChoice, SessionLimits};
use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::Cancel;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use fsl_eval::execution::{ExecuteLimits, ExecuteRequest, ExecuteSelection, SuppliedBackends};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::object_environment::ObjectEnvironment;

const MODEL: &[u8] = include_bytes!("../../../tests/fixtures/spine-model.semantic-ir.json");

fn unit() -> String {
    String::from(
        "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    profile p = \"filament.protocol.finite-global/v1\";\n\
    model M = \"acme/orders\";\n\
    function refers using v(): Boolean pure { protocol Fill }\n\
    protocol Fill using p over (input: M::Gadget) on origin {\n\
    role R on M::Gadget;\n\
    run sequence Main { }\n\
    finish End as (outcome: Boolean) { true };\n\
    }\n",
    )
}

/// TC-1121's FR-403-AC-14 runtime vector through the explicit no_std entry.
pub(super) fn no_std_protocol_reference_call() -> Result<Evaluation, CallFailure> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        unit().as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let packages = fsl_model_intake::package_input(
        [MODEL],
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .unwrap();
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("I1 admits the model");
    let package = CheckedPackage::link(
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "fixture".to_owned(),
            unit,
            models,
            Vec::new(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("the package checks"),
    );
    let request = ExecuteRequest {
        selection: ExecuteSelection::Function {
            name: QualifiedName::unqualified(
                "refers",
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("function name"),
            arguments: Vec::new(),
            environment: ObjectEnvironment::default(),
        },
        backend: ExecutionBackendChoice::Interpreter,
    };
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let limits = ExecuteLimits {
        prepare: fsl_eval::execution::PrepareLimits::default(),
        session: SessionLimits::default(),
    };
    let mut run = SuppliedRun::new(
        SuppliedLimits::default(),
        route::bounds(),
        route::builder(route::STORAGE_BYTES),
    )
    .expect("supplied run initializes");
    fsl_eval::execution::execute(
        &package,
        &request,
        &SuppliedBackends::default(),
        &limits,
        &mut meter,
        &mut run,
        &Cancel::new(),
    )
    .map(|executed| executed.evaluation)
}

#[test]
fn evaluating_a_protocol_reference_refuses_unsupported_feature() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        unit().as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let packages = fsl_model_intake::package_input(
        [MODEL],
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .unwrap();
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("I1 admits the model");
    let package = CheckedPackage::link(
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "fixture".to_owned(),
            unit,
            models,
            Vec::new(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("the package checks"),
    );
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let evaluation = package
        .call(
            &QualifiedName::unqualified(
                "refers",
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("refers is an identifier"),
            Vec::new(),
            &ObjectEnvironment::default(),
            &mut meter,
        )
        .expect("the call runs");
    let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) = evaluation.outcome else {
        panic!("a family refusal, not {:?}", evaluation.outcome);
    };
    assert_eq!(
        cause.catalog_code(),
        CatalogCode::new("unknown_required_feature", "unsupported-feature")
    );
}
