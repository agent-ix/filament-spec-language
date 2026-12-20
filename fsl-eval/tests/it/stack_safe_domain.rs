// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-5 (TC-902): domain entry points take 100,000-deep inputs on a
//! 512 KiB stack.
//!
//! `ModelSystem::has_native_result_domain` builds the FR-120 domain of a
//! value type through the model's clock-reference paths and
//! `Domain::of_bounded`; the deep type here is built in code, never parsed.

use crate::support::route;
use std::collections::BTreeMap;
use std::sync::Arc;

use filament_exact::{CardinalityBound, CollectionKind, CollectionType, ValueType};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{admit_unit, ModelPackageInput};
use fsl_semantics::model::observation::ObservationLimits;
use ix_trace_rs::trace;

use crate::model_simulation::{counters_document, PACKAGE};

const DEPTH: usize = 100_000;

fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(run)
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack")
}

/// The `test/counters` fixture package, checked with an empty unit.
fn counters() -> (CheckedPackage, ModelPackageInput) {
    let packages = fsl_model_intake::package_input(
        [counters_document(Vec::new(), false).as_slice()],
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the fixture document admits");
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\n\
         model M = \"{PACKAGE}\";\nfunction Noop using v(): Boolean pure {{ true }}\n",
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", "stack-safe-domain"),
        "stack-safe-domain.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 parses the unit");
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the model selection admits");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        built,
        models,
        Vec::new(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the unit assembles");
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("the unit checks");
    (CheckedPackage::link(graph), packages)
}

/// `depth` levels over `leaf`, alternating `Option<_>` and a sequence of zero
/// or one element.
fn option_and_sequence_chain(depth: usize, leaf: ValueType) -> ValueType {
    (0..depth).fold(leaf, |inner, level| {
        if level % 2 == 0 {
            ValueType::option(
                inner,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
        } else {
            ValueType::Collection(Arc::new(CollectionType::new(
                CollectionKind::Sequence,
                inner,
                Some(CardinalityBound::new(0, 1).expect("a nonempty bound")),
            )))
        }
    })
}

/// FR-356-AC-5 (TC-902): the model's native result domain of a 100,000-level
/// option and sequence chain is found, and that of the same chain over an
/// unbounded integer is not, on a 512 KiB stack.
#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn a_deep_result_type_has_a_native_domain_on_a_small_stack() {
    on_small_stack(|| {
        let (package, packages) = counters();
        let snapshots = BTreeMap::new();
        let system = ModelSystem::new(
            ModelSimulationRequest {
                input: ModelCheckInput::source(&package),
                packages: &packages,
                snapshots: &snapshots,
                initial: Vec::new(),
                universes: Vec::<PopulationUniverse>::new(),
                limits: fsl_eval::simulation::model::SubjectRunLimits {
                    normalization: ModelNormalizationLimits::default(),
                    observation: ObservationLimits::default(),
                    expansion: ExpansionLimits {
                        max_candidates: 1_000_000,
                    },
                    meter: ScalarLimits {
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
                        projection_bytes: 1 << 30,
                    },
                    emit: fsl_package::EmitLimits::fixture(),
                },
            },
            &mut route::root(&route::bounds()),
        )
        .expect("the system admits");
        let bounded = option_and_sequence_chain(DEPTH, ValueType::Boolean);
        assert!(system
            .has_native_result_domain(&bounded, &route::root(&route::bounds()))
            .expect("the original bounded-domain query completes"));
        let unbounded = option_and_sequence_chain(DEPTH, ValueType::Integer);
        assert!(!system
            .has_native_result_domain(&unbounded, &route::root(&route::bounds()))
            .expect("the original unbounded-domain query completes"));
    });
}
