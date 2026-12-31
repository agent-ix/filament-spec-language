// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hyper product closure evidence and independent core checking (FR-163).

use crate::certificate::hyper_match::{has_existential_match, has_universal_match};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::hyper::HyperForm;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::automaton::PropertyAutomaton;
use fsl_eval::context::EvalContext;
use fsl_eval::fairness::{Constraint, EdgeLabel, Identity};
use fsl_eval::hyper::{
    BodySense, CheckedStepMatch, ComponentStep, CopySwapInputs, HyperFinding, HyperInputs,
    HyperKey, HyperProduct, HyperState, HyperTransition, ParameterBinding, ProjectedInputs,
    ProjectedProduct, Property, WitnessInputs, WitnessProduct,
};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{CheckedHyperLetters, ModelEvaluator, ModelSystem};
use fsl_eval::simulation::{IdentityMap, IdentitySet, StateKey, SymmetryGroup, TransitionSystem};
use fsl_foundation::budget::OutputAdmissionFailure;
use ix_trace_rs::implements;

pub(crate) mod admission;
mod relation;
pub(crate) use fsl_replay_base::certificate::product::vocabulary;
pub use fsl_replay_base::model_check::outcome::{
    HyperExecutionEdges, HyperSubjectClosure, HyperTransitionEdge, HyperTransitionTuple,
    ProductClosure, ProductClosureCertificate, ProductStateKey,
};
pub use relation::HyperTupleStop;
use vocabulary::HyperProductMember;

use super::closure::{CertificateRejection, TemporalCertificateCheck};
use super::scc::{check_partition, CertificateState, ProductGraph};
use super::{CertificateLocus, CertificateRule};
use crate::{IncompleteCause, ModelCheckLimit, ModelCheckLimits};

impl CertificateState for ProductStateKey {
    fn locus(self) -> CertificateLocus {
        CertificateLocus::HyperProductState(self.0)
    }
}

/// The HP-1 serialization of a [`ProductClosureCertificate`].
pub trait ProductClosureRelationBytes {
    /// Serialize an HP-1 certificate as RFC 8785 JSON, without granting a verdict.
    ///
    /// # Errors
    /// Refuses a non-HP-1 certificate or an unencodable labelled edge.
    fn relation_bytes(&self) -> Result<Vec<u8>, ProductClosureRefusal>;
}

impl ProductClosureRelationBytes for ProductClosureCertificate {
    #[implements("FR-163-AC-10")]
    fn relation_bytes(&self) -> Result<Vec<u8>, ProductClosureRefusal> {
        #[derive(serde::Serialize)]
        struct RelationCertificate<'a> {
            form: &'static str,
            instance: &'a [(String, String)],
            closure: &'a [HyperSubjectClosure],
        }
        let ProductClosure::Relation(closure) = &self.closure else {
            return Err(ProductClosureRefusal::Input("relation-closure"));
        };
        if self.form != HyperForm::StepRelation
            || !self.instance.is_empty()
            || self.reduction.is_some()
            || self.components.is_some()
        {
            return Err(ProductClosureRefusal::Input("relation-certificate"));
        }
        fsl_foundation::canonical_json::encode(&RelationCertificate {
            form: "HP-1",
            instance: &self.instance,
            closure,
        })
        .map_err(|_| ProductClosureRefusal::Input("relation-certificate-encoding"))
    }
}

/// An independent product certificate check, with HP-1 tuple stop detail.
#[derive(Debug)]
pub enum ProductClosureCheck {
    /// Every required check passed.
    Accepted,
    /// A certificate rule failed at its actual member or tuple.
    Rejected(CertificateRejection),
    /// A request budget or cancellation stopped recomputation.
    Stopped {
        /// The existing settled incomplete cause.
        cause: IncompleteCause,
        /// The first unpaid tuple, only for an HP-1 tuple-budget stop.
        tuple: Option<HyperTupleStop>,
    },
    /// A clause evaluation stopped on a semantic family incomplete result.
    FamilyIncomplete(fsl_foundation::semantic_incomplete::SemanticIncomplete),
}

/// Original native bindings of the item whose product is independently reconstructed.
pub struct ProductClosureRequest<'a> {
    /// Authenticated checked owner, authored occurrence and original alias inputs.
    pub subject: super::subject::CheckedProductSubject<'a>,
}

/// The same native input shape used by the HP-1 check entry.
pub type ModelRelationClosureRequest<'a> = ProductClosureRequest<'a>;
/// The same native input shape used by the admitted-package hyper check entry.
pub type PackageHyperClosureRequest<'a> = ProductClosureRequest<'a>;

/// Projections needed by the upper HP-5 settlement over the checked subject.
#[doc(hidden)]
pub trait ProductInputs<'a> {
    /// The checker's own model subject of each alias, read under `route`.
    ///
    /// # Errors
    ///
    /// A kernel stop of the reading, carried as its refusal.
    fn model_subjects(
        &self,
        route: &EvalContext<'_>,
    ) -> Result<Vec<ModelSubject<'a>>, ProductClosureRefusal>;
    /// The selected checked hyper clause, read under `route`.
    ///
    /// # Errors
    ///
    /// The clause does not admit, or a kernel stop of the reading.
    fn hyper_clause(
        &self,
        route: &EvalContext<'_>,
    ) -> Result<admission::HyperClause<'a>, ProductClosureRefusal>;
}

impl<'a> ProductInputs<'a> for ProductClosureRequest<'a> {
    #[implements("FR-1051-AC-4")]
    fn model_subjects(
        &self,
        route: &EvalContext<'_>,
    ) -> Result<Vec<ModelSubject<'a>>, ProductClosureRefusal> {
        let mut subjects = Vec::new();
        crate::certificate::exact_ops::growth(&mut subjects, self.subject.subjects.len(), route)
            .map_err(|stop| kernel_refusal(route, stop))?;
        for subject in &self.subject.subjects {
            subjects.push(
                crate::certificate::subject::subject_model(subject, route)
                    .map_err(|stop| kernel_refusal(route, stop))?,
            );
        }
        Ok(subjects)
    }

    #[implements("FR-1051-AC-4")]
    fn hyper_clause(
        &self,
        route: &EvalContext<'_>,
    ) -> Result<admission::HyperClause<'a>, ProductClosureRefusal> {
        admission::hyper_clause(&self.subject, route)
            .map_err(|refusal| admission_refusal(route, refusal, "checked-hyper-clause"))
    }
}

impl<'a> ProductClosureRequest<'a> {
    #[implements("FR-1051-AC-4", "FR-163-AC-1")]
    fn with_hyper<T>(
        &self,
        exec: &mut EvalContext<'_>,
        read: impl FnOnce(
            &HyperOriginals<'_, 'a>,
            &mut EvalContext<'_>,
        ) -> Result<T, ProductClosureRefusal>,
    ) -> Result<T, ProductClosureRefusal> {
        let clause = self.hyper_clause(exec)?;
        let subjects = self.model_subjects(exec)?;
        let first = self
            .subject
            .subjects
            .first()
            .ok_or(ProductClosureRefusal::Input("hyper-subject"))?;
        read(
            &HyperOriginals {
                clause: &clause,
                evaluator: crate::certificate::subject::subject_simulation(first)
                    .input
                    .evaluator,
                subjects: &subjects,
            },
            exec,
        )
    }
}

struct RelationOriginals<'c, 'a> {
    evaluator: &'a dyn ModelEvaluator,
    subjects: &'c [ModelSubject<'a>],
}

/// Check HP-1 evidence against the selected checked occurrence.
///
/// # Errors
/// Refuses invalid original inputs or a reconstruction invariant failure.
#[implements("FR-163-AC-6")]
pub fn check_model_relation_closure(
    request: &ModelRelationClosureRequest<'_>,
    certificate: &ProductClosureCertificate,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<ProductClosureCheck, ProductClosureRefusal> {
    let descriptor = admission::relation_descriptor(&request.subject, exec)
        .map_err(|refusal| admission_refusal(exec, refusal, "checked-relation"))?;
    let subjects = request.model_subjects(exec)?;
    let first = request
        .subject
        .subjects
        .first()
        .ok_or(ProductClosureRefusal::Input("relation-subject"))?;
    let originals = RelationOriginals {
        evaluator: crate::certificate::subject::subject_simulation(first)
            .input
            .evaluator,
        subjects: &subjects,
    };
    match relation::check(&originals, &descriptor, certificate, limits, exec) {
        Err(ProductClosureRefusal::Stopped(cause)) => {
            Ok(ProductClosureCheck::Stopped { cause, tuple: None })
        }
        result => result,
    }
}

struct HyperOriginals<'c, 'a> {
    clause: &'c CheckedHyperClause,
    evaluator: &'a dyn ModelEvaluator,
    subjects: &'c [ModelSubject<'a>],
}

impl HyperOriginals<'_, '_> {
    fn hyper_clause(&self) -> Result<&CheckedHyperClause, ProductClosureRefusal> {
        Ok(self.clause)
    }
}

/// Independently reconstruct a package hyper proof through the shared checker.
///
/// # Errors
/// Preserves original-input and product reconstruction refusals.
#[implements("FR-163-AC-1")]
pub fn check_package_hyper_closure(
    request: &PackageHyperClosureRequest<'_>,
    certificate: &ProductClosureCertificate,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<ProductClosureCheck, ProductClosureRefusal> {
    request.with_hyper(exec, |originals, exec| {
        checked_hyper(originals, certificate, limits, exec)
    })
}

#[implements("FR-163-AC-1")]
#[doc(hidden)]
pub fn complete_package_hyper_scope(
    request: &PackageHyperClosureRequest<'_>,
    certificates: &[ProductClosureCertificate],
    exec: &mut EvalContext<'_>,
) -> Result<(), ProductClosureRefusal> {
    request.with_hyper(exec, |originals, exec| {
        complete_hyper_scope(originals, certificates, exec)
    })
}

/// A malformed original input or an invariant failure while reconstructing.
#[derive(Debug, thiserror::Error)]
pub enum ProductClosureRefusal {
    /// The original native construction failed physically during reconstruction.
    #[error("native construction failed: {0:?}")]
    NativeConstruction(fsl_eval::simulation::ExpansionFailure),
    /// A budget or cancellation stopped product reconstruction.
    #[error("hyper product certificate recomputation stopped")]
    Stopped(IncompleteCause),
    /// Model settlement preserved a source refusal from funded replay output.
    #[error(transparent)]
    Settlement(Box<super::settlement::ModelCheckSettlementError>),
    /// The product's clause evaluation produced a semantic incomplete result.
    #[error("hyper product clause evaluation is semantically incomplete")]
    FamilyIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The supplied subject or binding does not admit.
    #[error("hyper certificate input does not admit: {0}")]
    Input(&'static str),
    /// A subject's model does not admit.
    #[error("hyper certificate model does not admit: {0}")]
    Admission(Box<fsl_semantics::model::observation::AdmissionFailure>),
    /// Request-owned output storage refused retaining the original rejection.
    #[error("output admission refused certificate locus retention: {failure:?}")]
    OutputAdmission {
        /// The original rule and typed locus returned unchanged by the owner.
        rejection: CertificateRejection,
        /// The original typed owner denial.
        failure: filament_exact::Stop,
    },
    /// A canonical encoding the recomputation needs reached `identity.input_bytes`
    /// or failed to allocate: a limit of the request, not a checker fault.
    #[error("canonical encoding refused during recomputation: {0}")]
    Identity(fsl_foundation::diagnostic::EncodingRefusal),
    /// The product could not be constructed or expanded.
    #[error("hyper certificate recomputation failed: {0}")]
    Recompute(&'static str),
}

impl ProductClosureRefusal {
    /// The original physical request retained by product reconstruction.
    #[implements("FR-262-AC-14")]
    pub fn allocation_requested(&self) -> Option<usize> {
        match self {
            Self::NativeConstruction(stop) => stop.allocation_requested(),
            Self::Admission(failure) => failure.allocation_requested(),
            Self::Settlement(error) => error.native_allocation_requested(),
            Self::Identity(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested,
            }) => Some(*requested),
            Self::Identity(_)
            | Self::Stopped(_)
            | Self::FamilyIncomplete(_)
            | Self::Input(_)
            | Self::OutputAdmission { .. }
            | Self::Recompute(_) => None,
        }
    }
}

impl From<fsl_eval::simulation::ExpansionFailure> for ProductClosureRefusal {
    fn from(stop: fsl_eval::simulation::ExpansionFailure) -> Self {
        Self::NativeConstruction(stop)
    }
}

impl From<super::settlement::ModelCheckSettlementError> for ProductClosureRefusal {
    fn from(error: super::settlement::ModelCheckSettlementError) -> Self {
        Self::Settlement(Box::new(error))
    }
}

/// Canonicalize a product key without a digest or search-location identity.
///
/// # Errors
///
/// Refuses a key that has no bounded canonical encoding.
#[implements("FR-255-AC-1")]
pub fn product_state_key(
    key: &HyperKey,
    identity: IdentityLimits,
) -> Result<ProductStateKey, ProductClosureRefusal> {
    let bytes =
        filament_canonical::to_vec(key, filament_canonical::Limits::new(identity.input_bytes))
            .map_err(|error| {
                ProductClosureRefusal::Identity(fsl_foundation::diagnostic::EncodingRefusal::of(
                    &error, identity,
                ))
            })?;
    Ok(ProductStateKey(StateKey::from_canonical_bytes(bytes)))
}

fn rejected(rule: CertificateRule, key: ProductStateKey) -> TemporalCertificateCheck {
    TemporalCertificateCheck::Rejected(CertificateRejection {
        rule,
        at: key.locus(),
    })
}

/// The system of each alias over its own model (FR-173 "Event-position form"),
/// as the engine built it: a subject whose simulation selects several models
/// carries the snapshot provision reduced to that alias's model.
///
/// # Errors
///
/// A subject that does not admit.
#[implements("FR-173-AC-6")]
fn alias_systems<'a>(
    request: &HyperOriginals<'_, 'a>,
    exec: &mut EvalContext<'_>,
) -> Result<Vec<ModelSystem<'a>>, ProductClosureRefusal> {
    let clause = request.hyper_clause()?;
    let evaluator_clause = request.clause;
    request
        .subjects
        .iter()
        .zip(clause.identity().aliases())
        .map(|(subject, alias)| {
            let system = match evaluator_clause.package_subject_models() {
                Some(models) => ModelSystem::for_hyper_alias_with_package_models(
                    subject.simulation.clone(),
                    evaluator_clause,
                    alias.as_str(),
                    models,
                    exec,
                ),
                None => ModelSystem::for_hyper_alias(
                    subject.simulation.clone(),
                    evaluator_clause,
                    alias.as_str(),
                    exec,
                ),
            };
            system.map_err(|failure| match failure {
                stopped @ (fsl_semantics::model::observation::AdmissionFailure::Stopped(_)
                | fsl_semantics::model::observation::AdmissionFailure::Recorded(_)) => {
                    ProductClosureRefusal::Admission(Box::new(stopped))
                }
                _ => ProductClosureRefusal::Input("model-subject"),
            })
        })
        .collect()
}

/// Require one certificate for every admitted parameter binding, in order.
#[implements("FR-163-AC-1", "FR-163-AC-6")]
#[doc(hidden)]
pub fn complete_scope(
    request: &ProductClosureRequest<'_>,
    certificates: &[ProductClosureCertificate],
    exec: &mut EvalContext<'_>,
) -> Result<(), ProductClosureRefusal> {
    if certificates
        .first()
        .is_some_and(|certificate| certificate.form == HyperForm::StepRelation)
    {
        admission::relation_descriptor(&request.subject, exec)
            .map_err(|refusal| admission_refusal(exec, refusal, "checked-relation"))?;
        return if certificates.len() == 1 && certificates[0].instance.is_empty() {
            Ok(())
        } else {
            Err(ProductClosureRefusal::Input("certificate-scope"))
        };
    }
    request.with_hyper(exec, |originals, exec| {
        complete_hyper_scope(originals, certificates, exec)
    })
}

/// One object parameter of a hyper clause: its name, its object type and the
/// model system of its alias.
type ParameterSubject<'r, 'm> = (
    &'r str,
    &'r filament_exact::EffectiveId,
    &'r ModelSystem<'m>,
);

/// FR-125 "Instancing" over a clause's object parameters (ADR-023 HS-3),
/// re-derived by the checker (FR-1051: `fsl-engine-kernel` derives the producer's
/// tuples with its own code): the product of the parameters' admitted
/// instances, the first parameter varying slowest. The refusals come in
/// FR-125's order across all parameters: a required bound of any parameter,
/// then a subject with no initial state, then a conflicting identity, then no
/// instance when any parameter has none.
#[implements("FR-125-AC-13", "FR-125-AC-21", "FR-125-AC-22")]
fn instance_tuples(
    subjects: &[&ModelSystem<'_>],
    parameters: &[ParameterSubject<'_, '_>],
    exec: &EvalContext<'_>,
) -> Result<Vec<Vec<ParameterBinding>>, fsl_eval::simulation::model::NoClaimInstances> {
    use fsl_eval::simulation::model::NoClaimInstances;
    for (_, object, system) in parameters {
        system
            .check_parameter_bound(object, exec.bounds(), exec.builder())
            .map_err(NoClaimInstances::NotSimulated)?;
    }
    if subjects.iter().any(|subject| !subject.has_initial_state()) {
        return Err(NoClaimInstances::NoInitialState);
    }
    let mut conflicting = None;
    for (_, object, system) in parameters {
        conflicting = system
            .identity_conflict(object, exec.bounds(), exec.builder())
            .map_err(|stop| {
                NoClaimInstances::NotSimulated(fsl_eval::simulation::NotSimulated::from(stop))
            })?;
        if conflicting.is_some() {
            break;
        }
    }
    if let Some(conflict) = conflicting {
        return Err(NoClaimInstances::NotSimulated(
            fsl_eval::simulation::NotSimulated::ConflictingIdentity(Box::new(conflict)),
        ));
    }
    let mut tuples = vec![Vec::new()];
    for (name, object, system) in parameters {
        let instances = system
            .instances(
                &filament_exact::ValueType::Reference((*object).clone()),
                exec.bounds(),
                exec.builder(),
            )
            .map_err(NoClaimInstances::NotSimulated)?;
        if instances.is_empty() {
            return Err(NoClaimInstances::NoInstance);
        }
        let mut next = Vec::with_capacity(tuples.len() * instances.len());
        for tuple in &tuples {
            exec.bounds().poll().map_err(|stop| {
                NoClaimInstances::NotSimulated(fsl_eval::simulation::NotSimulated::from(stop))
            })?;
            for instance in &instances {
                exec.bounds().poll().map_err(|stop| {
                    NoClaimInstances::NotSimulated(fsl_eval::simulation::NotSimulated::from(stop))
                })?;
                let mut extended = tuple.clone();
                extended.push(ParameterBinding {
                    parameter: (*name).to_owned(),
                    instance: instance.clone(),
                });
                next.push(extended);
            }
        }
        tuples = next;
    }
    Ok(tuples)
}

fn complete_hyper_scope(
    request: &HyperOriginals<'_, '_>,
    certificates: &[ProductClosureCertificate],
    exec: &mut EvalContext<'_>,
) -> Result<(), ProductClosureRefusal> {
    let clause = request.hyper_clause()?;
    let systems = alias_systems(request, exec)?;
    let mut requests = Vec::with_capacity(clause.parameters().len());
    for parameter in clause.parameters() {
        let slot = clause
            .identity()
            .aliases()
            .iter()
            .position(|alias| alias.as_str() == parameter.alias())
            .ok_or(ProductClosureRefusal::Input("parameter-alias"))?;
        let system = systems
            .get(slot)
            .ok_or(ProductClosureRefusal::Input("parameter-subject"))?;
        requests.push((parameter.name(), parameter.object(), system));
    }
    let subjects: Vec<_> = systems.iter().collect();
    let tuples = instance_tuples(&subjects, &requests, exec).map_err(|refusal| match refusal {
        fsl_eval::simulation::model::NoClaimInstances::NotSimulated(
            fsl_eval::simulation::NotSimulated::Stopped(stop),
        ) => ProductClosureRefusal::Stopped(crate::certificate::exact_ops::stopped_cause(
            Box::new(stop),
        )),
        _ => ProductClosureRefusal::Input("parameter-universe"),
    })?;
    if tuples.len() != certificates.len() {
        return Err(ProductClosureRefusal::Input("certificate-scope"));
    }
    for (tuple, certificate) in tuples.iter().zip(certificates) {
        let expected: Vec<(String, String)> = tuple
            .iter()
            .map(|binding| (binding.parameter.clone(), binding.instance.key.clone()))
            .collect();
        if expected != certificate.instance {
            return Err(ProductClosureRefusal::Input("certificate-scope"));
        }
    }
    Ok(())
}

/// Independently reconstruct initial members, successors and fairness witnesses.
///
/// # Errors
///
/// Returns a refusal when the original program or its model inputs do not admit.
#[implements("FR-163-AC-1", "FR-090-AC-27")]
pub fn check_product_closure(
    request: &ProductClosureRequest<'_>,
    certificate: &ProductClosureCertificate,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<ProductClosureCheck, ProductClosureRefusal> {
    let result = if certificate.form == HyperForm::StepRelation {
        check_model_relation_closure(request, certificate, limits, exec)
    } else {
        request.with_hyper(exec, |originals, exec| {
            checked_hyper(originals, certificate, limits, exec)
        })
    };
    match result {
        Err(ProductClosureRefusal::Stopped(cause)) => {
            Ok(ProductClosureCheck::Stopped { cause, tuple: None })
        }
        Err(ProductClosureRefusal::FamilyIncomplete(cause)) => {
            Ok(ProductClosureCheck::FamilyIncomplete(*cause))
        }
        other => other,
    }
}

#[implements("FR-090-AC-27")]
fn checked_hyper(
    request: &HyperOriginals<'_, '_>,
    certificate: &ProductClosureCertificate,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<ProductClosureCheck, ProductClosureRefusal> {
    match check(request, certificate, limits, exec) {
        Ok(TemporalCertificateCheck::Accepted) => Ok(ProductClosureCheck::Accepted),
        Ok(TemporalCertificateCheck::Rejected(rejection)) => {
            Ok(ProductClosureCheck::Rejected(rejection))
        }
        Ok(TemporalCertificateCheck::Stopped(cause))
        | Err(ProductClosureRefusal::Stopped(cause)) => {
            Ok(ProductClosureCheck::Stopped { cause, tuple: None })
        }
        Ok(TemporalCertificateCheck::FamilyIncomplete(cause)) => {
            Ok(ProductClosureCheck::FamilyIncomplete(*cause))
        }
        Err(ProductClosureRefusal::FamilyIncomplete(cause)) => {
            Ok(ProductClosureCheck::FamilyIncomplete(*cause))
        }
        Ok(
            TemporalCertificateCheck::MemoryBoundReached { .. }
            | TemporalCertificateCheck::InstanceBoundReached { .. },
        ) => Err(ProductClosureRefusal::Recompute("unexpected-product-check")),
        Err(failure) => Err(failure),
    }
}

#[implements("FR-163-AC-1", "FR-163-AC-2", "FR-163-AC-3", "FR-163-AC-4")]
fn check(
    request: &HyperOriginals<'_, '_>,
    certificate: &ProductClosureCertificate,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<TemporalCertificateCheck, ProductClosureRefusal> {
    let clause = request.hyper_clause()?;
    let ProductClosure::Product(closure) = &certificate.closure else {
        return Err(ProductClosureRefusal::Input("product-closure"));
    };
    for pair in closure.windows(2) {
        if pair[0] >= pair[1] {
            return Ok(rejected(CertificateRule::Malformed, pair[1].clone()));
        }
    }
    let needs_components = matches!(
        certificate.form,
        HyperForm::Universal | HyperForm::ForallExistsSafety
    );
    if needs_components && certificate.components.is_none() {
        return Ok(TemporalCertificateCheck::Rejected(CertificateRejection {
            rule: CertificateRule::Malformed,
            at: CertificateLocus::CertificateMember(super::CertificateMember::Components),
        }));
    }
    if clause.form() != Some(certificate.form)
        || request.subjects.len() != clause.identity().aliases().len()
    {
        return Err(ProductClosureRefusal::Input("clause-or-subjects"));
    }
    let systems = alias_systems(request, exec)?;
    let slot = |alias: &str| {
        clause
            .identity()
            .aliases()
            .iter()
            .position(|known| known.as_str() == alias)
            .ok_or(ProductClosureRefusal::Input("model-alias"))
    };
    let variable_systems = clause
        .quantifiers()
        .iter()
        .map(|quantifier| {
            systems
                .get(slot(quantifier.model_alias())?)
                .ok_or(ProductClosureRefusal::Input("model-alias"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut instance = Vec::new();
    if certificate.instance.len() != clause.parameters().len() {
        return Err(ProductClosureRefusal::Input("instance"));
    }
    // FR-125 "Instancing" orders the refusals once for every parameter: the
    // bound, no initial state, a conflicting identity, then no instance. Over
    // an empty `initial` list the declared universe keys are bindable, so the
    // item reaches `no-initial-state` instead of refusing the key.
    let mut requests = Vec::with_capacity(clause.parameters().len());
    for parameter in clause.parameters() {
        requests.push((
            parameter.name(),
            parameter.object(),
            systems
                .get(slot(parameter.alias())?)
                .ok_or(ProductClosureRefusal::Input("parameter-alias"))?,
        ));
    }
    let subjects: Vec<&ModelSystem<'_>> = systems.iter().collect();
    let tuples = instance_tuples(&subjects, &requests, exec).map_err(|refusal| match refusal {
        fsl_eval::simulation::model::NoClaimInstances::NotSimulated(
            fsl_eval::simulation::NotSimulated::Stopped(stop),
        ) => ProductClosureRefusal::Stopped(crate::certificate::exact_ops::stopped_cause(
            Box::new(stop),
        )),
        fsl_eval::simulation::model::NoClaimInstances::NoInitialState => {
            ProductClosureRefusal::Input("no-initial-state")
        }
        fsl_eval::simulation::model::NoClaimInstances::NoInstance => {
            ProductClosureRefusal::Input("instance-key")
        }
        fsl_eval::simulation::model::NoClaimInstances::NotSimulated(_) => {
            ProductClosureRefusal::Input("parameter-universe")
        }
    })?;
    for (parameter, (name, key)) in clause.parameters().iter().zip(&certificate.instance) {
        if name != parameter.name() {
            return Err(ProductClosureRefusal::Input("parameter"));
        }
        let found = tuples
            .iter()
            .flatten()
            .find(|binding| &binding.parameter == name && &binding.instance.key == key)
            .ok_or(ProductClosureRefusal::Input("instance-key"))?;
        instance.push(found.clone());
    }
    let evaluator_clause = request.clause;
    let letters = CheckedHyperLetters::for_evaluator(
        request.evaluator,
        evaluator_clause,
        variable_systems.clone(),
        exec,
    )
    .map_err(|refusal| match refusal {
        fsl_eval::simulation::model::LettersRefusal::Stopped(record) => {
            ProductClosureRefusal::Stopped(crate::certificate::exact_ops::stopped_cause(Box::new(
                record,
            )))
        }
        fsl_eval::simulation::model::LettersRefusal::ReferenceBindingsAdmission(
            fsl_semantics::model::observation::AdmissionFailure::Stopped(stop),
        ) => kernel_refusal(exec, stop),
        fsl_eval::simulation::model::LettersRefusal::ReferenceBindingsAdmission(
            fsl_semantics::model::observation::AdmissionFailure::Recorded(record),
        ) => ProductClosureRefusal::Stopped(crate::certificate::exact_ops::stopped_cause(
            Box::new(record),
        )),
        fsl_eval::simulation::model::LettersRefusal::PackageHyperReferenceProjection(
            fsl_package_read::BareClauseRefusal::Stopped(stop),
        ) => kernel_refusal(exec, stop),
        _ => ProductClosureRefusal::Input("letters"),
    })?;
    let matcher = CheckedStepMatch::for_evaluator(request.evaluator, evaluator_clause);
    let copy = certificate.reduction.as_ref();
    let evaluator_copy = evaluator_clause.fairness_preserving_copy_group();
    if let Some(copy) = copy {
        let generators_match = copy.generators().len() == evaluator_copy.generators().len()
            && copy
                .generators()
                .iter()
                .zip(evaluator_copy.generators())
                .all(|(source, evaluator)| {
                    source.first() == evaluator.first()
                        && source.second() == evaluator.second()
                        && source.atoms() == evaluator.atoms()
                });
        if copy.classes() != evaluator_copy.classes() || !generators_match {
            return Err(ProductClosureRefusal::Input("copy-group"));
        }
    }
    let group = copy
        .map(|_| fsl_eval::hyper::copy_symmetry(evaluator_copy, exec.bounds()))
        .transpose()
        .map_err(|stop| kernel_refusal(exec, stop))?;
    let variables: Vec<&str> = clause.quantifiers().iter().map(|q| q.variable()).collect();
    let mut product = Product::build(ProductBuild {
        clause,
        evaluator_clause,
        instance: &instance,
        systems: variable_systems.clone(),
        letters: &letters,
        matcher: &matcher,
        copy_swap: copy.map(|_| CopySwapInputs {
            variables: variables.clone(),
            group: evaluator_copy,
        }),
        limits: *limits,
        exec,
    })?;
    if product.start(exec).is_err() {
        return Err(product_stop(&product, request, limits, exec)?);
    }
    let mut members = IdentitySet::default();
    for key in closure.iter().cloned() {
        poll_product(exec)?;
        members.insert(key);
    }
    let mut pending = VecDeque::new();
    let mut seen = IdentityMap::default();
    for state in product.initial(exec) {
        poll_product(exec)?;
        let state = canonical(&product, state, group.as_ref(), request, limits, exec)?;
        let key = product_state_key(&product.key(&state), limits.identity)?;
        if !members.contains(&key) {
            return Ok(rejected(CertificateRule::InitialMissing, key));
        }
        if !seen.contains_key(&key) {
            seen.insert(key.clone(), seen.len());
            pending.push_back((key, state));
        }
    }
    if seen.is_empty() {
        return Err(ProductClosureRefusal::Input("no-initial-state"));
    }
    let mut retained = Vec::new();
    let mut edges = Vec::new();
    let mut undefined = None;
    let mut violating = None;
    while let Some((key, state)) = pending.pop_front() {
        if let Err(record) = exec.poll() {
            return Ok(TemporalCertificateCheck::Stopped(
                crate::certificate::exact_ops::stopped_cause(record),
            ));
        }
        if retained.len() >= limits.limits.max_states {
            return Ok(stopped(
                ModelCheckLimit::MaxStates,
                u64::try_from(limits.limits.max_states)
                    .map_err(|_| ProductClosureRefusal::Input("max-states"))?,
            ));
        }
        if matches!(
            state.property,
            Property::Undefined { .. } | Property::MatchUndefined { .. }
        ) {
            undefined.get_or_insert_with(|| key.clone());
        }
        if matches!(state.property, Property::Rejected) {
            violating.get_or_insert_with(|| key.clone());
        }
        let expansion = match product.successors(&state, exec) {
            Ok(expansion) => expansion,
            Err(_) => return Err(product_stop(&product, request, limits, exec)?),
        };
        if expansion
            .findings
            .iter()
            .any(|finding| !matches!(finding, HyperFinding::Enabled { .. }))
        {
            undefined.get_or_insert_with(|| key.clone());
        }
        let source = *seen
            .get(&key)
            .ok_or(ProductClosureRefusal::Recompute("source-key"))?;
        for (transition, next) in expansion.successors {
            poll_product(exec)?;
            if edges.len() >= limits.limits.max_transitions {
                return Ok(stopped(
                    ModelCheckLimit::MaxTransitions,
                    u64::try_from(limits.limits.max_transitions)
                        .map_err(|_| ProductClosureRefusal::Input("max-transitions"))?,
                ));
            }
            let next = canonical(&product, next, group.as_ref(), request, limits, exec)?;
            let target_key = product_state_key(&product.key(&next), limits.identity)?;
            if !members.contains(&target_key) {
                return Ok(rejected(CertificateRule::SuccessorMissing, target_key));
            }
            let target = if let Some(target) = seen.get(&target_key) {
                *target
            } else {
                let target = seen.len();
                seen.insert(target_key.clone(), target);
                pending.push_back((target_key, next));
                target
            };
            edges.push((source, target, transition));
        }
        retained.push((key, state.property, expansion.findings));
    }
    // FR-163 checks the complete closure before letters, then the component
    // partition and witnesses before the form-specific violation rule.
    if let Some(key) = undefined {
        return Ok(rejected(CertificateRule::UndefinedMember, key));
    }
    let (checked, constraints) = fairness_graph(
        clause,
        &variable_systems,
        &retained,
        &edges,
        &product.automaton(),
        exec,
    )?;
    drop(product);
    if let Some(components) = &certificate.components {
        let result = check_partition(&checked, components, &constraints, exec)
            .map_err(|_| ProductClosureRefusal::Recompute("empty-product"))?;
        if !matches!(result, TemporalCertificateCheck::Accepted) {
            return Ok(result);
        }
    }
    if let Some(key) = violating {
        return Ok(rejected(CertificateRule::ViolatingMember, key));
    }
    Ok(TemporalCertificateCheck::Accepted)
}

fn stopped(limit: ModelCheckLimit, value: u64) -> TemporalCertificateCheck {
    TemporalCertificateCheck::Stopped(IncompleteCause::Stopped {
        stop: Box::new(limit.stop_record(value, None)),
    })
}

#[implements("FR-255-AC-1")]
fn canonical(
    product: &Product<'_, '_>,
    state: HyperState,
    group: Option<&SymmetryGroup>,
    request: &HyperOriginals<'_, '_>,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<HyperState, ProductClosureRefusal> {
    match group.and_then(|group| product.canonical(&state, group, exec)) {
        Some(Ok((state, _))) => Ok(state),
        Some(Err(_)) => Err(product_stop(product, request, limits, exec)?),
        None => Ok(state),
    }
}

enum Product<'r, 's> {
    Universal(HyperProduct<'r, 's>),
    Witness(WitnessProduct<'r, 's>),
    Projected(ProjectedProduct<'r, 's>),
}

struct ProductBuild<'r, 's, 'b, 'p> {
    clause: &'r CheckedHyperClause,
    evaluator_clause: &'r filament_checked::model::hyper::CheckedHyperClause,
    instance: &'r [ParameterBinding],
    systems: Vec<&'r ModelSystem<'s>>,
    letters: &'r CheckedHyperLetters<'r, 's>,
    matcher: &'r CheckedStepMatch<'r>,
    copy_swap: Option<CopySwapInputs<'r>>,
    limits: ModelCheckLimits,
    /// The route's context, whose cancellation the translation keeps.
    exec: &'p EvalContext<'b>,
}

impl<'r, 's> Product<'r, 's> {
    fn build(inputs: ProductBuild<'r, 's, '_, '_>) -> Result<Self, ProductClosureRefusal> {
        let ProductBuild {
            clause,
            evaluator_clause,
            instance,
            systems,
            letters,
            matcher,
            copy_swap,
            limits,
            exec,
        } = inputs;
        let result = match clause.form() {
            Some(HyperForm::Universal | HyperForm::SingleExistential) => HyperProduct::new(
                HyperInputs {
                    systems,
                    instance,
                    body: evaluator_clause.formula(),
                    profile: evaluator_clause.profile(),
                    sense: if matches!(clause.form(), Some(HyperForm::SingleExistential)) {
                        BodySense::Itself
                    } else {
                        BodySense::Negated
                    },
                    letters,
                    matcher: has_universal_match(evaluator_clause).then_some(matcher),
                    max_automaton_states: limits.max_automaton_states,
                    copy_swap,
                    key_generators: Vec::new(),
                    constraint: None,
                },
                exec,
            )
            .map(Self::Universal),
            Some(HyperForm::ForallExistsSafety) => WitnessProduct::new(
                WitnessInputs {
                    systems,
                    instance,
                    body: evaluator_clause.formula(),
                    profile: evaluator_clause.profile(),
                    universal: evaluator_clause
                        .quantifiers()
                        .iter()
                        .filter(|quantifier| {
                            quantifier.kind()
                                == filament_checked::model::hyper::QuantifierKind::Forall
                        })
                        .count(),
                    letters,
                    universal_match: has_universal_match(evaluator_clause).then_some(matcher),
                    existential_match: has_existential_match(evaluator_clause).then_some(matcher),
                    max_automaton_states: limits.max_automaton_states,
                    max_witness_set: limits.max_witness_set,
                },
                exec,
            )
            .map(Self::Witness),
            Some(HyperForm::ProjectionAligned) => ProjectedProduct::new(
                ProjectedInputs {
                    systems,
                    instance,
                    body: evaluator_clause.formula(),
                    profile: evaluator_clause.profile(),
                    align_skip: evaluator_clause.align_skip(),
                    letters,
                    matcher: has_universal_match(evaluator_clause).then_some(matcher),
                    max_automaton_states: limits.max_automaton_states,
                },
                exec,
            )
            .map(Self::Projected),
            _ => return Err(ProductClosureRefusal::Input("form")),
        };
        result.map_err(|error| match error {
            fsl_eval::automaton::AutomatonError::StateLimit { limit } => {
                ProductClosureRefusal::Stopped(IncompleteCause::Stopped {
                    stop: Box::new(ModelCheckLimit::MaxAutomatonStates.stop_record(limit, None)),
                })
            }
            fsl_eval::automaton::AutomatonError::Cancelled(_) => match exec.poll() {
                Err(record) => ProductClosureRefusal::Stopped(
                    crate::certificate::exact_ops::stopped_cause(record),
                ),
                Ok(()) => ProductClosureRefusal::Recompute("automaton"),
            },
            _ => ProductClosureRefusal::Recompute("automaton"),
        })
    }

    fn start(&mut self, exec: &mut EvalContext<'_>) -> Result<(), ProductClosureRefusal> {
        let result = match self {
            Self::Universal(product) => product.start(exec),
            Self::Witness(product) => product.start(exec),
            Self::Projected(product) => product.start(exec),
        };
        result.map_err(|stop| {
            if stop.allocation_requested().is_some() {
                ProductClosureRefusal::NativeConstruction(stop)
            } else {
                ProductClosureRefusal::Recompute("initial-product")
            }
        })
    }

    fn automaton(&self) -> std::cell::Ref<'_, PropertyAutomaton> {
        match self {
            Self::Universal(product) => product.automaton(),
            Self::Witness(product) => product.automaton(),
            Self::Projected(product) => product.automaton(),
        }
    }

    fn take_halt(&self) -> Option<fsl_eval::hyper::HyperProductHalt> {
        match self {
            Self::Universal(product) => product.take_halt(),
            Self::Witness(product) => product.take_halt(),
            Self::Projected(product) => product.take_halt(),
        }
    }
}

#[implements("FR-090-AC-27")]
#[implements("FR-255-AC-1")]
fn product_stop(
    product: &Product<'_, '_>,
    request: &HyperOriginals<'_, '_>,
    limits: &ModelCheckLimits,
    probe: &EvalContext<'_>,
) -> Result<ProductClosureRefusal, ProductClosureRefusal> {
    use fsl_eval::hyper::HyperProductHalt;
    let clause = request.hyper_clause()?;
    let stopped = |limit: ModelCheckLimit, value: u64| {
        ProductClosureRefusal::Stopped(IncompleteCause::Stopped {
            stop: Box::new(limit.stop_record(value, None)),
        })
    };
    Ok(
        match product
            .take_halt()
            .ok_or(ProductClosureRefusal::Recompute("product-halt"))?
        {
            HyperProductHalt::Expansion {
                stop: stop @ fsl_eval::simulation::ExpansionFailure::Allocation { .. },
                ..
            } => ProductClosureRefusal::NativeConstruction(stop),
            halt @ HyperProductHalt::Encoding(_) => encoding_product_stop(halt),
            HyperProductHalt::Atom(fsl_eval::model_subject::AtomStop::Refused(outcome)) => {
                match *outcome {
                    fsl_eval::simulation::model::ClauseOutcome::Allocation {
                        requested, ..
                    } => ProductClosureRefusal::NativeConstruction(
                        fsl_eval::simulation::ExpansionFailure::allocation(requested),
                    ),
                    _ => ProductClosureRefusal::Recompute("product-halt"),
                }
            }
            HyperProductHalt::Atom(fsl_eval::model_subject::AtomStop::Unobservable(stop))
                if stop.allocation_requested().is_some() =>
            {
                ProductClosureRefusal::NativeConstruction(stop)
            }
            HyperProductHalt::Automaton(value) => {
                stopped(ModelCheckLimit::MaxAutomatonStates, value)
            }
            HyperProductHalt::WitnessSet(_) => {
                stopped(ModelCheckLimit::MaxWitnessSet, limits.max_witness_set)
            }
            HyperProductHalt::Stopped(stop) => ProductClosureRefusal::Stopped(
                crate::certificate::exact_ops::stopped_cause(Box::new(stop)),
            ),
            HyperProductHalt::Cancelled(source) => {
                ProductClosureRefusal::Stopped(IncompleteCause::Stopped {
                    stop: Box::new(fsl_foundation::stop_record::StopRecord::interruption(
                        source,
                    )),
                })
            }
            HyperProductHalt::Expansion { component, stop } => match stop {
                fsl_eval::simulation::ExpansionFailure::Stopped(record)
                    if record.setting == Some("expansion.max_candidates") =>
                {
                    let quantifier = clause
                        .quantifiers()
                        .get(component)
                        .ok_or(ProductClosureRefusal::Recompute("halt-component"))?;
                    let slot = clause
                        .identity()
                        .aliases()
                        .iter()
                        .position(|alias| alias == quantifier.model_alias())
                        .ok_or(ProductClosureRefusal::Recompute("halt-alias"))?;
                    let subject = request
                        .subjects
                        .get(slot)
                        .ok_or(ProductClosureRefusal::Recompute("halt-subject"))?;
                    stopped(
                        ModelCheckLimit::MaxCandidates,
                        subject.simulation.limits.expansion.max_candidates,
                    )
                }
                fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                    ProductClosureRefusal::Stopped(IncompleteCause::Stopped {
                        stop: Box::new(record),
                    })
                }
                fsl_eval::simulation::ExpansionFailure::Allocation { .. } => {
                    ProductClosureRefusal::NativeConstruction(stop)
                }
                fsl_eval::simulation::ExpansionFailure::Fault(_)
                | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_) => {
                    ProductClosureRefusal::Recompute("expansion")
                }
            },
            HyperProductHalt::ConstraintUndefined(_) => {
                // Core products apply no selected state constraint. A halt
                // here refuses reconstruction; it can never accept a proof.
                ProductClosureRefusal::Recompute("constraint-undefined")
            }
            HyperProductHalt::Atom(fsl_eval::model_subject::AtomStop::FamilyIncomplete(cause))
            | HyperProductHalt::ConstraintFamilyIncomplete(cause) => {
                ProductClosureRefusal::FamilyIncomplete(cause)
            }
            HyperProductHalt::AutomatonKey(_)
            | HyperProductHalt::Atom(_)
            | HyperProductHalt::Fault(_) => ProductClosureRefusal::Recompute("product-halt"),
        },
    )
}

#[implements("FR-255-AC-1")]
fn encoding_product_stop(halt: fsl_eval::hyper::HyperProductHalt) -> ProductClosureRefusal {
    match halt {
        fsl_eval::hyper::HyperProductHalt::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
        ) => ProductClosureRefusal::NativeConstruction(
            fsl_eval::simulation::ExpansionFailure::allocation(requested),
        ),
        fsl_eval::hyper::HyperProductHalt::Encoding(other) => {
            ProductClosureRefusal::Identity(other)
        }
        _ => ProductClosureRefusal::Recompute("product-halt"),
    }
}

/// The refusal of an admission read: a stop it met is carried, any other
/// refusal is the input `input` that does not admit.
fn admission_refusal(
    route: &EvalContext<'_>,
    refusal: crate::execute::ReplayRefusal,
    input: &'static str,
) -> ProductClosureRefusal {
    match refusal {
        crate::execute::ReplayRefusal::Stopped(record) => {
            ProductClosureRefusal::Stopped(crate::certificate::exact_ops::stopped_cause(record))
        }
        crate::execute::ReplayRefusal::ValueMaterialization(stop) => kernel_refusal(route, stop),
        _ => ProductClosureRefusal::Input(input),
    }
}

/// The refusal of a kernel stop the route met: its stop record stops the
/// check, an allocation or capacity failure is the native construction
/// failure it is, and a semantic refusal establishes no value.
fn kernel_refusal(route: &EvalContext<'_>, stop: filament_exact::Stop) -> ProductClosureRefusal {
    match route.route().stop_record(stop) {
        Ok(record) => {
            ProductClosureRefusal::Stopped(crate::certificate::exact_ops::stopped_cause(record))
        }
        Err(fsl_foundation::stop_record::NotAStop(filament_exact::Stop::Semantic(_))) => {
            ProductClosureRefusal::Recompute("kernel-semantic-refusal")
        }
        Err(fsl_foundation::stop_record::NotAStop(stop)) => {
            ProductClosureRefusal::NativeConstruction(stop.into())
        }
    }
}

impl Product<'_, '_> {
    /// Every initial state of the product, in declaration order.
    fn initial(&self, exec: &mut EvalContext<'_>) -> Vec<HyperState> {
        match self {
            Self::Universal(product) => product.initial(exec),
            Self::Witness(product) => product.initial(exec),
            Self::Projected(product) => product.initial(exec),
        }
    }

    fn key(&self, state: &HyperState) -> HyperKey {
        match self {
            Self::Universal(product) => product.key(state),
            Self::Witness(product) => product.key(state),
            Self::Projected(product) => product.key(state),
        }
    }

    fn canonical(
        &self,
        state: &HyperState,
        group: &SymmetryGroup,
        exec: &mut EvalContext<'_>,
    ) -> Option<
        Result<
            (HyperState, fsl_eval::simulation::Permutation),
            fsl_eval::simulation::ExpansionFailure,
        >,
    > {
        match self {
            Self::Universal(product) => product.canonical(state, group, exec),
            Self::Witness(_) | Self::Projected(_) => None,
        }
    }

    fn successors(
        &self,
        state: &HyperState,
        exec: &mut EvalContext<'_>,
    ) -> Result<
        fsl_eval::simulation::Expansion<HyperTransition, HyperState, HyperFinding>,
        fsl_eval::simulation::ExpansionFailure,
    > {
        match self {
            Self::Universal(product) => product.successors(state, exec),
            Self::Witness(product) => product.successors(state, exec),
            Self::Projected(product) => product.successors(state, exec),
        }
    }
}

#[implements("FR-163-AC-1", "FR-163-AC-2")]
fn fairness_graph(
    clause: &CheckedHyperClause,
    systems: &[&ModelSystem<'_>],
    members: &[HyperProductMember],
    edges: &[(usize, usize, HyperTransition)],
    automaton: &PropertyAutomaton,
    exec: &EvalContext<'_>,
) -> Result<(ProductGraph<ProductStateKey>, Vec<Constraint>), ProductClosureRefusal> {
    use filament_semantic_value::fairness::FairnessGranularity;
    use filament_semantic_value::model_transition::ModelTransition;
    let mut joints = BTreeSet::new();
    for (_, _, edge) in edges {
        poll_product(exec)?;
        joints.insert(edge);
    }
    let mut joint_ids = BTreeMap::new();
    for (index, joint) in joints.iter().enumerate() {
        poll_product(exec)?;
        let identity = Identity::new(
            u64::try_from(index).map_err(|_| ProductClosureRefusal::Recompute("joint-count"))?,
        );
        joint_ids.insert(*joint, identity);
    }
    let mut enabled = BTreeSet::<(usize, &ModelTransition)>::new();
    for (_, _, findings) in members {
        poll_product(exec)?;
        for finding in findings {
            poll_product(exec)?;
            if let HyperFinding::Enabled {
                component,
                transitions,
            } = finding
            {
                for transition in transitions {
                    poll_product(exec)?;
                    enabled.insert((*component, transition));
                }
            }
        }
    }
    let mut enabled_ids = BTreeMap::new();
    for (index, key) in enabled.iter().enumerate() {
        poll_product(exec)?;
        let index = index
            .checked_add(joint_ids.len())
            .ok_or(ProductClosureRefusal::Recompute("identity-count"))?;
        let identity = Identity::new(
            u64::try_from(index).map_err(|_| ProductClosureRefusal::Recompute("identity-count"))?,
        );
        enabled_ids.insert(*key, identity);
    }
    let mut graph = ProductGraph::new();
    let mut vertices = Vec::new();
    for (key, _, findings) in members {
        poll_product(exec)?;
        let mut enabled = Vec::new();
        for finding in findings {
            poll_product(exec)?;
            if let HyperFinding::Enabled {
                component,
                transitions,
            } = finding
            {
                for transition in transitions {
                    poll_product(exec)?;
                    enabled.push(
                        *enabled_ids
                            .get(&(*component, transition))
                            .ok_or(ProductClosureRefusal::Recompute("enabled-identity"))?,
                    );
                }
            }
        }
        vertices.push(
            graph
                .add_state(key.clone(), enabled)
                .map_err(|_| ProductClosureRefusal::Recompute("checker-vertex"))?,
        );
    }
    for (source, target, transition) in edges {
        poll_product(exec)?;
        let label = if !transition.0.is_empty()
            && transition
                .0
                .iter()
                .all(|step| matches!(step, ComponentStep::Stutter))
        {
            EdgeLabel::Stutter
        } else {
            EdgeLabel::Transition(
                *joint_ids
                    .get(transition)
                    .ok_or(ProductClosureRefusal::Recompute("joint-identity"))?,
            )
        };
        graph
            .add_edge(
                *vertices
                    .get(*source)
                    .ok_or(ProductClosureRefusal::Recompute("edge-source"))?,
                *vertices
                    .get(*target)
                    .ok_or(ProductClosureRefusal::Recompute("edge-target"))?,
                label,
            )
            .map_err(|_| ProductClosureRefusal::Recompute("edge"))?;
    }
    let mut constraints = Vec::new();
    for (component, quantifier) in clause.quantifiers().iter().enumerate() {
        poll_product(exec)?;
        let system = systems
            .get(component)
            .ok_or(ProductClosureRefusal::Input("component-system"))?;
        for constraint in quantifier.fairness() {
            poll_product(exec)?;
            let operation = constraint.operation();
            let text = system
                .operation_text(operation.declaring_type(), operation.name())
                .ok_or(ProductClosureRefusal::Input("fairness-operation"))?;
            let kind = constraint.kind();
            let mut covered = Vec::new();
            for ((owner, transition), identity) in &enabled_ids {
                poll_product(exec)?;
                if *owner != component || transition.operation() != text {
                    continue;
                }
                let mut identities = vec![*identity];
                for (joint, id) in &joint_ids {
                    poll_product(exec)?;
                    if matches!(joint.0.get(component), Some(ComponentStep::Model(taken)) if taken == *transition)
                    {
                        identities.push(*id);
                    }
                }
                covered.push(identities);
            }
            match constraint.granularity() {
                FairnessGranularity::Whole => constraints.push(
                    super::fairness::enablement_constraint(kind, covered.into_iter().flatten()),
                ),
                FairnessGranularity::Each => {
                    for ids in covered {
                        poll_product(exec)?;
                        constraints.push(super::fairness::enablement_constraint(kind, ids));
                    }
                }
            }
        }
    }
    if matches!(clause.form(), Some(HyperForm::ForallExistsSafety)) {
        let mut accepting = Vec::new();
        for (index, (_, property, _)) in members.iter().enumerate() {
            poll_product(exec)?;
            if matches!(property, Property::Witnesses(witnesses) if witnesses.members().is_empty())
            {
                accepting.push(vertices[index]);
            }
        }
        graph
            .add_acceptance_set(accepting)
            .map_err(|_| ProductClosureRefusal::Recompute("witness-acceptance"))?;
    } else if matches!(clause.form(), Some(HyperForm::Universal)) {
        // Without an acceptance set of the automaton, every live member is
        // accepting.
        let sets = automaton.acceptance_set_count();
        for set in 0..sets.max(1) {
            poll_product(exec)?;
            let mut accepting = Vec::new();
            for (index, (_, property, _)) in members.iter().enumerate() {
                poll_product(exec)?;
                if matches!(property, Property::After(at) if sets == 0 || automaton.is_accepting_in(set, *at))
                {
                    accepting.push(vertices[index]);
                }
            }
            graph.add_acceptance_set(accepting).map_err(|_| {
                ProductClosureRefusal::Recompute(if sets == 0 {
                    "live-acceptance"
                } else {
                    "automaton-acceptance"
                })
            })?;
        }
    }
    Ok((graph, constraints))
}

fn poll_product(exec: &EvalContext<'_>) -> Result<(), ProductClosureRefusal> {
    exec.bounds()
        .poll()
        .map_err(|stop| kernel_refusal(exec, stop))
}

#[cfg(test)]
mod identity_stop_tests {
    use super::{encoding_product_stop, ProductClosureRefusal};
    use fsl_eval::hyper::HyperProductHalt;
    use fsl_foundation::diagnostic::{EncodingRefusal, LimitExceeded};
    use fsl_foundation::Setting;
    use ix_trace_rs::trace;

    /// The recorded-halt conversion used after start and canonicalization
    /// keeps the byte ceiling; physical allocation remains a separate stop.
    #[test]
    #[trace("FR-255-AC-1", "FR-259-AC-7")]
    fn a_recorded_encoding_halt_keeps_its_limit_at_the_product_stop() {
        let limit = LimitExceeded::new(Setting::IdentityInputBytes, 7, 9);
        let ProductClosureRefusal::Identity(EncodingRefusal::Limit(carried)) =
            encoding_product_stop(HyperProductHalt::Encoding(EncodingRefusal::Limit(
                limit.clone(),
            )))
        else {
            panic!("the recorded encoding halt keeps its typed limit");
        };
        assert_eq!(carried, limit);
        let allocation =
            encoding_product_stop(HyperProductHalt::Encoding(EncodingRefusal::Allocation {
                requested: 64,
            }));
        assert_eq!(allocation.allocation_requested(), Some(64));
        assert!(matches!(
            allocation,
            ProductClosureRefusal::NativeConstruction(_)
        ));
        assert!(matches!(
            encoding_product_stop(HyperProductHalt::Encoding(EncodingRefusal::NoEncoding(
                "non-finite float".to_owned()
            ))),
            ProductClosureRefusal::Identity(EncodingRefusal::NoEncoding(_))
        ));
    }
}
