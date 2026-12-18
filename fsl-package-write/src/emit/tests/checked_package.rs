// SPDX-License-Identifier: AGPL-3.0-or-later

use crate::{CheckedPackage, EmitLimits, EmitRequest};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_semantics::check::PackageDeclarations;
use ix_trace_rs::trace;

/// The emitted name comes from the required package manifest name.
#[trace("TC-253", "FR-087-AC-3")]
#[test]
fn emitted_package_retains_declared_name() {
    const TEXT: &[u8] = b"function f using v(): Boolean pure { true }";
    let source =
        fsl_semantics::check::admitted_source(fsl_foundation::SourceIdentity::new("a", "u"), TEXT);
    let mut declarations = PackageDeclarations::new(
        source.clone(),
        "test/package",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.functions = vec![fsl_forms::FunctionDeclaration::new(
        "f",
        Vec::new(),
        fsl_forms::TypeForm::builtin(
            fsl_forms::BuiltinType::Boolean,
            fsl_foundation::Span { start: 0, end: 0 },
        ),
        None,
        fsl_forms::Expression::boolean(true),
    )];
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect("a constant function checks");
    let whole_unit = move |_: &_| {
        fsl_foundation::source::provenance::SourceRegion::new(source.clone(), 0, TEXT.len() as u64)
            .ok()
    };
    let lock = crate::emit::emit(
        &CheckedPackage::link(graph),
        &EmitRequest::new(EmitLimits::fixture()).regions(&whole_unit),
    )
    .expect("the package emits")
    .package()
    .identity()
    .lock
    .clone();
    let emitted = fsl_package_base::internal::emitted_package(
        "test/package",
        &lock,
        fsl_foundation::budget::AccountingPolicy::V1,
        |_| Ok::<_, core::convert::Infallible>(vec![1, 2, 3]),
    )
    .expect("the encoder is infallible");
    assert_eq!(emitted.name(), "test/package");
    assert_eq!(emitted.bytes(), [1, 2, 3]);
}
