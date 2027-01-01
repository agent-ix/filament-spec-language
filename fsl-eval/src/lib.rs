// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! ADR-011 §6.1 layer 5, S6a (ADR-011 §7.3 X-8): the evaluator
//! `value::expression` -- `CheckedPackage::call` and `evaluate` through
//! [`value::CheckedPackageEvaluation`], the S6a seam and its
//! `ReferenceEvaluation` hook, the family evaluators, and the layer-5
//! prototype v2 function-package codec -- the finite exploration engine
//! [`simulation`], the property-automaton and fairness paths [`automaton`] and
//! [`fairness`] over the source-free kernels in `fsl-eval-kernel`, and the
//! self-composition product [`hyper`] the model checker explores.
//!

#![cfg_attr(kani, feature(proc_macro_hygiene, stmt_expr_attributes))]

//! This crate depends on layer 4 (`fsl-package-base` and `fsl-package-read`),
//! layer 3 (`fsl-semantics`), `fsl-eval-kernel`, F (`fsl-foundation`) and K
//! (`filament-exact`). It never names the root crate. Every later layer depends
//! on this crate, never the other way.
//!
//! # Where the evaluation interface lives (FR-401-AC-3)
//!
//! The interface types are defined in `filament-eval` and `filament-semantic-value`,
//! and resolve at their new paths:
//!
//! ```
//! use filament_eval::{CallFailure, EvalOutcome, Evaluation, FamilyOutcome, FamilyResult};
//! use filament_semantic_value::call::WrongSnapshotCause;
//! use filament_semantic_value::catalog::{
//!     CatalogCode, CatalogCoded, Category, InternalFault, UndefinedCoded, UndefinedReason,
//!     UndefinedRecord,
//! };
//! use filament_semantic_value::supplied_stop::{
//!     SuppliedFailure, SuppliedStop, UnsupportedHelperStop,
//! };
//! ```
//!
//! No former path resolves from another crate:
//!
//! ```compile_fail,E0432
//! use fsl_eval::value::Evaluation;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_eval::value::CallFailure;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_semantics::family::FamilyOutcome;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_semantics::family::FamilyResult;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_semantics::family::EvalOutcome;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_foundation::diagnostic::InternalFault;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_foundation::InternalFault;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_semantics::value::supplied::SuppliedStop;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_semantics::value::supplied::SuppliedRun;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_semantics::model::refusal::render_identity;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_semantics::value::modulo;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_semantics::check::WrongSnapshotCause;
//! ```
//!

//! # Checked-term admission (TC-136)
//!
//! These public-API fixtures pair accepted typed handles with rejected raw
//! bytes and freely constructed wire records. Each rejected call has its own
//! fixture so an earlier type error cannot hide a later admission attempt.
//!
//! ```no_run
//! use fsl_eval::value::CheckedPackageEvaluation;
//! use fsl_foundation::QualifiedName;
//! use fsl_package_base::CheckedPackage;
//! use filament_checked::model::expression::ExpressionRecord;
//! use fsl_semantics::model::object_environment::ObjectEnvironment;
//! use fsl_eval::context::EvalContext;
//! fn accepted(package: &CheckedPackage, name: &QualifiedName, expression: &ExpressionRecord,
//!             objects: &ObjectEnvironment, ctx: &mut EvalContext<'_>) {
//!     let _ = package.call(name, vec![], objects, ctx);
//!     let _ = package.evaluate(expression, vec![], objects, ctx);
//! }
//! ```
//!
//! ```compile_fail,E0308
//! use fsl_eval::value::CheckedPackageEvaluation;
//! use fsl_package_base::CheckedPackage;
//! use fsl_semantics::model::object_environment::ObjectEnvironment;
//! use fsl_eval::context::EvalContext;
//! struct WireExpression { name: &'static str }
//! fn rejected(package: &CheckedPackage, objects: &ObjectEnvironment, ctx: &mut EvalContext<'_>) {
//!     let _ = package.call(b"unchecked".as_slice(), vec![], objects, ctx);
//! }
//! ```
//!
//! # Canonical checked-node descriptors (FR-400-AC-12)
//!
//! The canonical operation vocabulary and borrowed node descriptor are
//! available from `filament-checked`:
//!
//! ```no_run
//! use filament_checked::{NodeKind, NodeRead};
//! use filament_exact::Value;
//! use filament_semantic_value::location::{ExpressionLocation as Location, ExpressionOwner as Origin};
//! use filament_exact::ValueType;
//! fn canonical(value_type: &ValueType, location: &Location) {
//!     let operation: NodeKind<usize, &Value> = NodeKind::Local(0);
//!     let _descriptor = NodeRead {
//!         operation,
//!         value_type,
//!         location,
//!     };
//! }
//! let _ = canonical;
//! let _ = (Location::root(Origin::Expression), ValueType::Boolean);
//! ```
//!
//! A descriptor does not admit an expression to the public evaluator:
//!
//! ```compile_fail,E0308
//! use fsl_eval::value::CheckedPackageEvaluation;
//! use fsl_package_base::CheckedPackage;
//! use fsl_semantics::model::object_environment::ObjectEnvironment;
//! use filament_checked::{NodeKind, NodeRead};
//! use filament_exact::{Value, ValueType};
//! use fsl_eval::context::EvalContext;
//! use filament_semantic_value::location::{ExpressionLocation as Location, ExpressionOwner as Origin};
//! fn rejected(package: &CheckedPackage, objects: &ObjectEnvironment, ctx: &mut EvalContext<'_>) {
//!     let value_type = ValueType::Boolean;
//!     let location = Location::root(Origin::Expression);
//!     let descriptor = NodeRead {
//!         operation: NodeKind::<usize, &Value>::Local(0),
//!         value_type: &value_type,
//!         location: &location,
//!     };
//!     let _ = package.evaluate(&descriptor, vec![], objects, ctx);
//! }
//! ```
//!
//! The operation alone is rejected for the same reason:
//!
//! ```compile_fail,E0308
//! use fsl_eval::value::CheckedPackageEvaluation;
//! use fsl_package_base::CheckedPackage;
//! use fsl_semantics::model::object_environment::ObjectEnvironment;
//! use filament_checked::NodeKind;
//! use filament_exact::Value;
//! use fsl_eval::context::EvalContext;
//! fn rejected(package: &CheckedPackage, objects: &ObjectEnvironment, ctx: &mut EvalContext<'_>) {
//!     let operation = NodeKind::<usize, &Value>::Local(0);
//!     let _ = package.evaluate(&operation, vec![], objects, ctx);
//! }
//! ```
//!
//! ```compile_fail,E0308
//! use fsl_eval::value::CheckedPackageEvaluation;
//! use fsl_package_base::CheckedPackage;
//! use fsl_semantics::model::object_environment::ObjectEnvironment;
//! use fsl_eval::context::EvalContext;
//! struct WireExpression { name: &'static str }
//! fn rejected(package: &CheckedPackage, objects: &ObjectEnvironment, ctx: &mut EvalContext<'_>) {
//!     let _ = package.call(&WireExpression { name: "unchecked" }, vec![], objects, ctx);
//! }
//! ```
//!
//! ```compile_fail,E0308
//! use fsl_eval::value::CheckedPackageEvaluation;
//! use fsl_package_base::CheckedPackage;
//! use fsl_semantics::model::object_environment::ObjectEnvironment;
//! use fsl_eval::context::EvalContext;
//! struct WireExpression { name: &'static str }
//! fn rejected(package: &CheckedPackage, objects: &ObjectEnvironment, ctx: &mut EvalContext<'_>) {
//!     let _ = package.evaluate(b"unchecked".as_slice(), vec![], objects, ctx);
//! }
//! ```
//!
//! ```compile_fail,E0308
//! use fsl_eval::value::CheckedPackageEvaluation;
//! use fsl_package_base::CheckedPackage;
//! use fsl_semantics::model::object_environment::ObjectEnvironment;
//! use fsl_eval::context::EvalContext;
//! struct WireExpression { name: &'static str }
//! fn rejected(package: &CheckedPackage, objects: &ObjectEnvironment, ctx: &mut EvalContext<'_>) {
//!     let _ = package.evaluate(&WireExpression { name: "unchecked" }, vec![], objects, ctx);
//! }
//! ```
//!
//! A checked expression cannot be freely constructed, even when its result
//! is intended to be a simple Boolean.
//!
//! ```compile_fail,E0616
//! use filament_checked::model::expression::CheckedExpression;
//! use filament_semantic_value::checking::CheckingLimits;
//! fn hand_built(expression: CheckedExpression) -> CheckedExpression {
//!     CheckedExpression {
//!         parameters: vec![],
//!         root: expression.root,
//!         slots: 0,
//!         effective_limits: CheckingLimits::default(),
//!     }
//! }
//! ```
//!
//! The checked call has no additional runtime authority arguments. The same
//! typed setup above compiles without the extra pair.
//!
//! ```compile_fail,E0061
//! use fsl_eval::value::CheckedPackageEvaluation;
//! use fsl_foundation::QualifiedName;
//! use fsl_package_base::CheckedPackage;
//! use fsl_semantics::model::object_environment::ObjectEnvironment;
//! use fsl_eval::context::EvalContext;
//! fn rejected(package: &CheckedPackage, name: &QualifiedName,
//!             objects: &ObjectEnvironment, ctx: &mut EvalContext<'_>) {
//!     let authority = ("legacy", r#"{ "version": 1, "name": "orders" }"#);
//!     let _ = package.call(name, vec![], objects, ctx, authority);
//! }
//! ```
//!
//! ```compile_fail,E0061
//! use fsl_eval::value::CheckedPackageEvaluation;
//! use fsl_foundation::QualifiedName;
//! use fsl_package_base::CheckedPackage;
//! use fsl_semantics::model::object_environment::ObjectEnvironment;
//! use fsl_eval::context::EvalContext;
//! fn rejected(package: &CheckedPackage, name: &QualifiedName,
//!             objects: &ObjectEnvironment, ctx: &mut EvalContext<'_>) {
//!     let authority = ("legacy", r#"{ "objects": ["Order", "Line"], "id": "orders-model" }"#);
//!     let _ = package.call(name, vec![], objects, ctx, authority);
//! }
//! ```
//!
//! ```compile_fail,E0061
//! use fsl_eval::value::CheckedPackageEvaluation;
//! use fsl_foundation::QualifiedName;
//! use fsl_package_base::CheckedPackage;
//! use fsl_semantics::model::object_environment::ObjectEnvironment;
//! use fsl_eval::context::EvalContext;
//! fn rejected(package: &CheckedPackage, name: &QualifiedName,
//!             objects: &ObjectEnvironment, ctx: &mut EvalContext<'_>) {
//!     let authority = ("legacy", r#"{ "limits": {"depth": 8}, "profile": "strict" }"#);
//!     let _ = package.call(name, vec![], objects, ctx, authority);
//! }
//! ```
//!
//! ```compile_fail,E0061
//! use fsl_eval::value::CheckedPackageEvaluation;
//! use fsl_foundation::QualifiedName;
//! use fsl_package_base::CheckedPackage;
//! use fsl_semantics::model::object_environment::ObjectEnvironment;
//! use fsl_eval::context::EvalContext;
//! fn rejected(package: &CheckedPackage, name: &QualifiedName,
//!             objects: &ObjectEnvironment, ctx: &mut EvalContext<'_>) {
//!     let authority = ("legacy", r#"{ "enabled": true, "mode": "batch" }"#);
//!     let _ = package.call(name, vec![], objects, ctx, authority);
//! }
//! ```
//!

/// FR-286: the typed refusal pairs produced by evaluation.
pub const CATALOG_PAIRS: &[fsl_foundation::diagnostic::CatalogCode] = &[
    fsl_foundation::diagnostic::CatalogCode::new("cancelled", "caller-cancelled"),
    fsl_foundation::diagnostic::CatalogCode::new("cardinality_out_of_bound", "above-maximum"),
    fsl_foundation::diagnostic::CatalogCode::new(
        "dangling_reference",
        "absent-target-in-complete-population",
    ),
    fsl_foundation::diagnostic::CatalogCode::new("foreign_reference", "foreign-universe"),
    fsl_foundation::diagnostic::CatalogCode::new("incomplete_population", "incomplete-scope"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_runtime_input", "invalid-value"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_runtime_input", "wrong-value-kind"),
    fsl_foundation::diagnostic::CatalogCode::new("undefined_expression", "unproved-nonzero"),
    fsl_foundation::diagnostic::CatalogCode::new("undefined_expression", "unproved-presence"),
    fsl_foundation::diagnostic::CatalogCode::new("undefined_expression", "unproved-range"),
    fsl_foundation::diagnostic::CatalogCode::new(
        "unsupported_construct",
        "collection-write-not-computed",
    ),
    fsl_foundation::diagnostic::CatalogCode::new("unsupported_construct", "expression-form"),
    fsl_foundation::diagnostic::CatalogCode::new("unsupported_construct", "not-yet-implemented"),
    fsl_foundation::diagnostic::CatalogCode::new("stage_limit_exceeded", "work-budget-exceeded"),
    fsl_foundation::diagnostic::CatalogCode::new("missing_declaration", "missing-name"),
    fsl_foundation::diagnostic::CatalogCode::new("resource_exhausted", "allocation-failed"),
    fsl_foundation::diagnostic::CatalogCode::new("resource_exhausted", "candidate-order-run-storage"),
    fsl_foundation::diagnostic::CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
    fsl_foundation::diagnostic::CatalogCode::new(
        "runtime_invariant",
        "established-invariant-broken",
    ),
    fsl_foundation::diagnostic::CatalogCode::new("wrong_snapshot", "forbidden-pre-read"),
    fsl_foundation::diagnostic::CatalogCode::new("wrong_snapshot", "wrong-anchor"),
];

pub mod automaton;
pub mod bare;
pub mod context;
pub mod execution;
pub mod fairness;
mod fault;
pub mod hyper;
pub mod model_subject;
pub mod probabilistic;
pub mod semantic_incomplete;
pub mod simulation;
pub mod smt;
pub mod temporal;
pub mod value;

#[cfg(test)]
pub(crate) mod test_ids;

#[cfg(test)]
pub(crate) mod test_support;

#[cfg(test)]
pub(crate) mod test_clock_reference;

#[cfg(test)]
#[path = "../../tests/support/native_clock.rs"]
pub(crate) mod test_native_clock;

#[cfg(test)]
pub(crate) mod test_native_clock_model;

#[cfg(test)]
#[global_allocator]
static TEST_ALLOCATOR: fsv_failing_allocator::FailingAllocator =
    fsv_failing_allocator::FailingAllocator;
