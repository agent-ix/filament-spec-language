// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-9 (TC-902) support: a checked package from source text whose
//! input is nested far past the default limits, and the small-stack thread
//! every route test runs on.

use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::SourceIdentity;
use fsl_package::{link_prepared, CheckedPackage, EmitLimits, UseEmissionBudget};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;

/// The stack every route test runs on.
pub(crate) const STACK: usize = 512 * 1024;

/// Run `run` on a thread with a [`STACK`]-byte stack: a recursive walk on
/// the way overflows the test instead of passing quietly.
pub(crate) fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(run)
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack")
}

/// Check the deep recording fixture under its own construction owner.
pub(crate) fn deep_package(
    profiles: &str,
    body: String,
    levels: usize,
    checker_storage: &StorageBudget,
) -> CheckedPackage {
    let document = crate::litmus::document();
    let unit = crate::litmus::unit_text_with(profiles, &body);
    let (declarations, checking) = deep_declarations(&document, unit, levels);
    let bounds = Bounds::new(*fixture_bounds().limits(), Cancel::new());
    let mut owner =
        UseEmissionBudget::for_execution(EmitLimits::fixture(), &bounds, checker_storage);
    let graph = owner
        .check_source_with_execution(
            declarations,
            CheckMode::Linked,
            checking,
            &fsl_eval::value::S6aRewardEvaluator,
            &bounds,
            checker_storage,
            false,
        )
        .expect("the recording fixture checks under its Builder owner");
    link_prepared(graph, owner).expect("the recording fixture links")
}

/// The package of the whole `unit` text over the domain `document`, parsed
/// and checked under limits raised to fit a `levels`-deep input.
pub(crate) fn deep_unit(document: &[u8], unit: String, levels: usize) -> CheckedPackage {
    let (declarations, checking) = deep_declarations(document, unit, levels);
    let graph = declarations
        .check(
            CheckMode::Linked,
            checking,
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

fn deep_declarations(
    document: &[u8],
    unit: String,
    levels: usize,
) -> (PackageDeclarations, CheckingLimits) {
    let packages =
        match fsl_model_intake::package_input([document], fixture_bounds(), fixture_storage()) {
            Ok(packages) => packages,
            Err(fsl_model_intake::ReadFailure::Refused(refusal)) => {
                panic!("the domain admits: {refusal:?}")
            }
            Err(fsl_model_intake::ReadFailure::Stopped(stop)) => std::panic::panic_any(stop),
        };
    let limits = fsl_cst::SyntaxLimits {
        source_bytes: unit.len() + 1,
        tokens: 16 * levels + unit.len(),
        nodes: 64 * levels + unit.len(),
        ..fsl_cst::SyntaxLimits::default()
    };
    let context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &context,
        SourceIdentity::new("agent-ix", "stack-safe"),
        "stack-safe.native",
        unit.as_bytes(),
        limits,
    )
    .expect("S1 parses the unit");
    assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the model selection admits")
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_form(
            &context,
            text,
            fsl_cst::SyntaxLimits::default(),
            &filament_exact::Cancel::new(),
        )
    })
    .expect("the operation clauses parse");
    let checking = CheckingLimits::new(u64::MAX)
        .with_nodes(u64::MAX >> 8)
        .with_input_bytes(u64::MAX);
    // A deep unit holds more builder bytes than the fixtures' storage.
    let storage = StorageBudget::new(StorageClass::Builder, 1 << 32);
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "package".to_owned(),
        built,
        models,
        Vec::new(),
        fixture_bounds(),
        &storage,
    )
    .expect("the unit assembles")
    .with_unwritten_refinements();
    (declarations, checking)
}
