// SPDX-License-Identifier: AGPL-3.0-or-later
//! The same native Option variant can originate in a source literal or a
//! fresh indexed choice; only the actual clone branch supplies that authority.

use std::sync::Arc;

use filament_eval::StorageLimits;
use filament_exact::{Cancel, PhysicalStop, Stop, Value, ValueArc, ValueType};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::intake::SelectedModels;
use ix_trace_rs::trace;

use super::super::{ModelKeyError, ModelKeyExpansionError};
use super::values::tests::roomy_bounds;
use super::Domain;
use crate::context::{EvalContext, StorageSettings};

fn with_source_absent(use_value: impl FnOnce(&Value)) {
    let parser = fsl_cst::ParserContext::new();
    let text = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function seed using v(): Option<Boolean> pure { absent }\n";
    let parsed = fsl_cst::parse(
        &parser,
        fsl_foundation::SourceIdentity::new("test", "chooser-absent"),
        "chooser-absent.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the native source parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("native source forms");
    let kernel_bounds = roomy_bounds(Cancel::new());
    let kernel_storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 30);
    let graph = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "chooser-absent".to_owned(),
        unit,
        SelectedModels::default(),
        Vec::new(),
        &kernel_bounds,
        &kernel_storage,
    )
    .expect("native declarations")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::value::S6aRewardEvaluator,
    )
    .expect("the native absent function checks");
    let identity = graph
        .function_identity("seed")
        .expect("actual function identity");
    let function = graph
        .checked()
        .functions()
        .function_by_identity(&identity)
        .expect("actual checked function");
    let filament_checked::node::NodeKind::Literal(filament_checked::node::CheckedLiteral(value)) =
        function.body().kind()
    else {
        panic!("the authored absent is an original checked literal");
    };
    assert!(matches!(value, Value::Option(option) if option.payload().is_none()));
    use_value(value);
}

/// The first value of `domain`, chosen under a route whose builder owner
/// holds `builder_bytes`.
fn choose(domain: &Domain, builder_bytes: u64) -> Result<Option<Value>, ModelKeyExpansionError> {
    let bounds = roomy_bounds(Cancel::new());
    let ctx = EvalContext::route_root(
        &bounds,
        StorageLimits {
            pending_bytes: 1 << 20,
            builder_bytes,
        },
        StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.session_bytes",
        },
    );
    domain.nth_with_origins(0, &ctx).map(|value| {
        value.map(|(value, origins)| {
            assert!(origins.is_empty());
            value
        })
    })
}

/// A copy of the source literal for a support list.
fn copied(source: &Value) -> Value {
    let (bounds, storage) = crate::test_support::context();
    source
        .checked_copy(&bounds, &storage)
        .expect("a fixture literal copies")
}

#[trace("FR-226-AC-13")]
#[test]
fn source_absent_support_retains_its_original_shared_backing() {
    with_source_absent(|source| {
        let domain = Domain::Listed(vec![copied(source)]);
        let Value::Option(chosen) = choose(&domain, 1 << 20)
            .expect("native source choice completes")
            .expect("one support value")
        else {
            panic!("Option choice");
        };
        let Value::Option(original) = source else {
            panic!("source Option");
        };
        assert!(
            ValueArc::ptr_eq(&chosen, original),
            "native Listed preserves its original source literal backing"
        );
        assert!(chosen.payload().is_none());
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn fresh_absent_choice_is_not_misclassified_as_a_borrowed_source_seed() {
    with_source_absent(|source| {
        let domain = Domain::Option {
            payload_type: Arc::new(ValueType::Boolean),
            inner: Box::new(Domain::Boolean),
        };
        let Value::Option(chosen) = choose(&domain, 1 << 20)
            .expect("fresh native choice completes")
            .expect("absent value")
        else {
            panic!("Option choice");
        };
        let Value::Option(original) = source else {
            panic!("source Option");
        };
        assert!(
            !ValueArc::ptr_eq(&chosen, original),
            "same Value variant has genuinely new native backing"
        );
        assert!(chosen.payload().is_none());
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn denied_source_backing_admission_stops_before_the_native_clone_is_returned() {
    with_source_absent(|source| {
        let domain = Domain::Listed(vec![copied(source)]);
        let result = choose(&domain, 0);
        assert!(
            matches!(
                &result,
                Err(ModelKeyExpansionError::Key(ModelKeyError::Stopped(record)))
                    if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                        && record.bound == Some(0)
            ) || matches!(
                &result,
                Err(ModelKeyExpansionError::Expansion(stop))
                    if stop.stop_record().is_some_and(|record| {
                        record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                            && record.bound == Some(0)
                    })
            ),
            "an unfunded seed copy is the builder storage stop: {result:?}"
        );
    });
}
