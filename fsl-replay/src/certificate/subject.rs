// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 "No producer objects" (QSL-3501, rows O-2, O-8 and O-9): the
//! subject a check entry takes, as plain data the checker builds its own
//! model input from.
//!
//! A request names its package by a handle ([`SubjectPackage`]: the checked
//! source package, or the package route's [`PackageModelInput`]) and carries
//! the caller-supplied members of FR-120's subject ([`SubjectBinding`]) and
//! its limits ([`SubjectRunLimits`]). The checker reads its
//! [`ModelCheckInput`] from the handle with its own code, so the evaluator
//! and the tables it evaluates are always the checked package's, never a
//! value the producer built and paired.

use filament_exact::ScalarLimits;
use fsl_eval::model_subject::{
    CapacityBinding, ModelInstance, ModelSubject, ProtocolSubject, RoleBinding,
};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, PackageModelInput, PopulationUniverse,
};
use fsl_eval::simulation::protocol::ResolvedMemory;
use fsl_foundation::bound::ProofBound;
use fsl_package::{CheckedPackage, EmitLimits, SourceRead};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::PackageInput;
use fsl_semantics::model::observation::{DocumentProvision, DocumentRef, ObservationLimits};

/// FR-120's caller-supplied subject members other than the checked package.
///
/// The provider and analyze operations combine this value with the package
/// and their limits to admit one model system before running any item; a
/// check entry combines it with a [`SubjectPackage`] and
/// [`SubjectRunLimits`] in a [`CheckedSubject`].
#[derive(Clone)]
pub struct SubjectBinding<'a> {
    /// FR-056's domain package input.
    pub packages: &'a PackageInput,
    /// The snapshot documents selected by `initial`.
    pub snapshots: &'a DocumentProvision,
    /// Initial states selected from `snapshots`, in request order.
    pub initial: Vec<DocumentRef>,
    /// The finite key sets for the subject's populations.
    pub universes: Vec<PopulationUniverse>,
}

/// The limits a checked subject's model system runs under: FR-106's
/// normalization and document limits, the per-expansion candidate bound,
/// the evaluation meter and the emission ceiling.
#[derive(Clone, Copy, Debug)]
pub struct SubjectRunLimits {
    /// The normalization limits FR-106 admission takes.
    pub normalization: ModelNormalizationLimits,
    /// FR-106's document limits.
    pub observation: ObservationLimits,
    /// The per-expansion candidate bound.
    pub expansion: ExpansionLimits,
    /// The evaluation meter budget; each clause evaluation gets a fresh meter.
    pub meter: ScalarLimits,
    /// The ceiling on the canonical bytes of each package emission the
    /// subject's analysis makes (`emit.output_bytes`, FR-264 Behavior 5).
    pub emit: EmitLimits,
}

/// The checked package a subject is over, by route.
#[derive(Clone, Copy)]
pub enum SubjectPackage<'p> {
    /// The source route (FR-531): the checked package and, where the run
    /// holds one, its strict read of the package's own emission. The read
    /// is a hint the checker validates against the package before use
    /// (`SourceRead::admitted_for`); without it, or when it does not stand
    /// for this package, the package is emitted and read back.
    Source {
        /// The checked package.
        package: &'p CheckedPackage,
        /// The run's held strict read, if any.
        read: Option<SourceRead<'p>>,
    },
    /// The package route (FR-940): the owner of the admitted package's
    /// tables.
    Package(&'p PackageModelInput<'p>),
}

impl<'p> SubjectPackage<'p> {
    /// The checker's own model input: every table and the evaluator read
    /// from this one package.
    pub(crate) fn input(&self) -> ModelCheckInput<'p> {
        match *self {
            Self::Source { package, read } => {
                let mut input = ModelCheckInput::source(package);
                input.source_read = read;
                input
            }
            Self::Package(owner) => owner.input(),
        }
    }
}

/// A check entry's model subject: the package handle, the binding, the
/// limits and the ADR-014 B-4 proof bounds the item is qualified by.
#[derive(Clone)]
pub struct CheckedSubject<'a> {
    /// The checked package the subject is over.
    pub package: SubjectPackage<'a>,
    /// The caller-supplied subject members.
    pub binding: SubjectBinding<'a>,
    /// The limits its model system runs under.
    pub limits: SubjectRunLimits,
    /// The proof bounds the item is qualified by.
    pub proof_bounds: Vec<ProofBound>,
}

impl<'a> CheckedSubject<'a> {
    /// FR-120's simulation request over the checker's own model input.
    pub(crate) fn simulation(&self) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input: self.package.input(),
            packages: self.binding.packages,
            normalization: self.limits.normalization,
            snapshots: self.binding.snapshots,
            initial: self.binding.initial.clone(),
            universes: self.binding.universes.clone(),
            observation: self.limits.observation,
            expansion: self.limits.expansion,
            meter: self.limits.meter,
            emit: self.limits.emit,
        }
    }

    /// FR-125's model subject over the checker's own model input.
    pub(crate) fn model_subject(&self) -> ModelSubject<'a> {
        ModelSubject {
            simulation: self.simulation(),
            proof_bounds: self.proof_bounds.clone(),
        }
    }
}

/// A check entry's protocol subject (FR-205, ADR-027 PS-1): a
/// [`CheckedSubject`] together with one protocol clause of its package and
/// the clause's bindings, all plain data.
#[derive(Clone)]
pub struct ProtocolCheckSubject<'a> {
    /// The model subject the protocol's roles act on.
    pub model: CheckedSubject<'a>,
    /// The declared name of one protocol clause of the subject's package.
    pub protocol: String,
    /// The selected object for a reference-typed `over` parameter.
    pub over: ModelInstance,
    /// A binding for each static role.
    pub roles: Vec<RoleBinding>,
    /// A binding for each `symbolic(<name>)` queue capacity (FSpec FR-785).
    pub capacities: Vec<CapacityBinding>,
    /// The resolved memory model of each outermost `parallel` (FR-219).
    pub memory: ResolvedMemory,
}

impl<'a> ProtocolCheckSubject<'a> {
    /// FR-205's protocol subject over the checker's own model input.
    #[allow(
        dead_code,
        reason = "QSL-3501: the protocol-closure entries take it in the protocol commit"
    )]
    pub(crate) fn protocol_subject(&self) -> ProtocolSubject<'a> {
        ProtocolSubject {
            model: self.model.model_subject(),
            protocol: self.protocol.clone(),
            over: self.over.clone(),
            roles: self.roles.clone(),
            capacities: self.capacities.clone(),
            memory: self.memory.clone(),
        }
    }
}

#[cfg(test)]
mod tests {
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_eval::simulation::model::ModelEvaluator;
    use ix_trace_rs::trace;

    use super::*;

    fn package() -> CheckedPackage {
        use filament_exact::{NodeKey, PathSegment, Presence, ValueType};
        use filament_semantic_value::declaration::{
            CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
        };
        let record = CompositeDeclaration::new(
            NodeKey::new("fixture", vec![PathSegment::Text("Money".to_owned())], 0)
                .expect("a fixture node"),
            "Money",
            CompositeShape::Record(vec![FieldDeclaration::new(
                "amount_minor",
                ValueType::Integer,
                Presence::Required,
            )]),
        );
        let mut declarations = fsl_semantics::check::PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = TypeEnvironment::new([record], []).expect("the record admits");
        CheckedPackage::link(
            declarations
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &fsl_eval::value::S6aRewardEvaluator,
                )
                .expect("the package checks"),
        )
    }

    fn same(evaluator: &dyn ModelEvaluator, package: &CheckedPackage) -> bool {
        std::ptr::addr_eq(evaluator, package)
    }

    /// QSL-3501 hand vector 3: the source handle's input evaluates with the
    /// package it names and reads its tables from it, whichever package a
    /// caller holds beside it.
    #[trace("FR-1051-AC-4")]
    #[test]
    fn the_source_input_is_the_named_package_s_own() {
        let a = package();
        let b = package();
        let input = SubjectPackage::Source {
            package: &a,
            read: None,
        }
        .input();
        assert!(same(input.evaluator, &a));
        assert!(!same(input.evaluator, &b));
        assert!(input.source.is_some_and(|source| std::ptr::eq(source, &a)));
        assert!(input.source_read.is_none());
        assert!(input.package_owner().is_none());
    }
}
