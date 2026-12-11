// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared native storage used by independent refinement implementations.

pub use super::history::HistoryValues;
pub use super::liveness::AbstractClass as AbstractClassData;
pub use super::map::Lifting;
pub use super::package::{
    Expression as PackageExpression, Field as PackageField, Object as PackageObject,
    OperationTarget as PackageOperationTarget, Population as PackagePopulation,
    RefinementPackageStep as PackageStep, Target as PackageTarget,
};
pub use super::protocol_system::{
    AbstractProtocolSystem as AbstractProtocolSystemData, ProtocolSystemKind, ReplayStop,
    ReplayTransitions,
};
pub use super::read::{
    MappingExpressionView, ObjectMappingView, RefinementMemberView, StepMappingView,
};
pub use super::vocabulary::RefinementSystemsData;
