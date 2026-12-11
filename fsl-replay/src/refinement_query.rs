// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-492: the facade's refinement-query entry (FR-315 "Refinement queries").
//! A consumer encodes the `Initial` or the `Step { row }` simulation query of
//! a refinement with [`encode_refinement_query`] through the `fsl_replay`
//! root without naming [`crate::spine`] or `fsl_eval` (ADR-011 FB-05, T-12
//! rule (a)).
//!
//! The types here are replay-owned wrappers, not re-exports (FR-100-AC-8: no
//! `fsl_replay` re-export names a `fsl_eval` path). They add no digest, hash
//! or revision and compute none: the request holds the checked package and
//! subjects it was built from, unchanged.
//!
//! The refinement node's `steps` array is the rows in declaration order, so
//! the `row` of a `Step { row }` query is the row's position among the
//! refinement's rows as written.

use filament_checked::key::DeclarationKey;
use filament_exact::{NodeKey, ScalarLimits};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, PopulationUniverse,
};
use fsl_eval::smt::{self, RefinementCertificateRequest};
use fsl_foundation::bound::ProofBound;
use fsl_foundation::ident::PopulationName;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{DocumentProvision, DocumentRef, ObservationLimits};

use fsl_package::CheckedPackage;
use ix_trace_rs::implements;

use crate::application::CheckedClosureHandle;
use crate::certificate::subject::{
    CheckedSubject, SubjectBinding, SubjectPackage, SubjectRunLimits,
};
use crate::{
    CertificateCheckLimits, CertificateRejection, RefinementSmtCertificate, SmtEncodingRefusal,
    SmtProofCheck,
};

mod handoff;
pub use handoff::RefinementHandoffRefusal;

pub(crate) fn refinement_step_rows(package: &CheckedPackage, key: &NodeKey) -> Option<u64> {
    package
        .checker_record()
        .refinement_emitting(key)
        .map(|(refinement, _)| refinement.steps().len())
        .and_then(|rows| u64::try_from(rows).ok())
}

/// One simulated population and its finite key set.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct RefinementUniverse {
    /// The population's declaration key.
    pub population: DeclarationKey,
    /// The object keys the population may hold.
    pub keys: Vec<String>,
}

/// One subject of a refinement query, the concrete or the abstract model
/// (FR-314's subject): the provisions its initial states are read from, the
/// initial states, the finite universes, the per-expansion candidate bound,
/// the limits and the proof bounds it is qualified by. The provision maps and
/// document labels are passed through unchanged (QSL-1282 scope). Build one
/// with [`RefinementQuerySubject::new`].
#[non_exhaustive]
pub struct RefinementQuerySubject<'a> {
    /// FR-056's domain package input.
    pub packages: &'a ModelPackageInput,
    /// The FR-106 snapshot provision.
    pub snapshots: &'a DocumentProvision,
    /// The initial states: documents of `snapshots`.
    pub initial: Vec<DocumentRef>,
    /// For each simulated population, its finite key set.
    pub universes: Vec<RefinementUniverse>,
    /// The most candidates one expansion generates.
    pub max_candidates: u64,
    /// The normalization limits FR-106 admission takes.
    pub normalization: ModelNormalizationLimits,
    /// FR-106's document limits.
    pub observation: ObservationLimits,
    /// The evaluation meter budget; each clause evaluation gets a fresh meter.
    pub meter: ScalarLimits,
    /// The ceiling on the canonical bytes of each package emission the
    /// item's analysis makes (`emit.output_bytes`, FR-264 Behavior 5).
    pub emit: fsl_package_base::EmitLimits,
    /// The ADR-014 B-4 proof bounds the item is qualified by.
    pub proof_bounds: Vec<ProofBound>,
}

impl RefinementUniverse {
    /// The universe of `keys` for the population `population` declared in
    /// `package`, by declared name.
    pub fn for_population(package: &str, population: &PopulationName, keys: Vec<String>) -> Self {
        Self::new(
            DeclarationKey {
                package: package.to_owned(),
                node: format!("ix://{package}/{}", population.as_str()),
            },
            keys,
        )
    }

    /// The universe of `keys` for the population declared by `population`.
    pub fn new(population: DeclarationKey, keys: Vec<String>) -> Self {
        Self { population, keys }
    }
}

impl<'a> RefinementQuerySubject<'a> {
    /// A subject over the provisions `packages` and `snapshots`, starting at
    /// `initial`, simulating `universes`, with at most `max_candidates` per
    /// expansion, the evaluation budget `meter` and the emission ceiling
    /// `emit`. The normalization and
    /// observation limits are their defaults and there are no proof bounds;
    /// set the public fields to change them.
    pub fn new(
        packages: &'a ModelPackageInput,
        snapshots: &'a DocumentProvision,
        initial: Vec<DocumentRef>,
        universes: Vec<RefinementUniverse>,
        max_candidates: u64,
        meter: ScalarLimits,
        emit: fsl_package_base::EmitLimits,
    ) -> Self {
        Self {
            packages,
            snapshots,
            initial,
            universes,
            max_candidates,
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            meter,
            emit,
            proof_bounds: Vec::new(),
        }
    }
}

impl RefinementQuerySubject<'_> {
    /// The checked subject this facade subject stands for over `package`:
    /// the one builder path from the facade into the checker.
    pub(crate) fn checked<'p>(&'p self, package: &'p CheckedPackage) -> CheckedSubject<'p> {
        CheckedSubject {
            reference_budget: None,
            package: SubjectPackage::Source {
                package,
                read: None,
            },
            binding: SubjectBinding {
                packages: self.packages,
                snapshots: self.snapshots,
                initial: self.initial.clone(),
                universes: self
                    .universes
                    .iter()
                    .map(|universe| PopulationUniverse {
                        population: universe.population.clone(),
                        keys: universe.keys.clone(),
                    })
                    .collect(),
            },
            limits: SubjectRunLimits {
                normalization: self.normalization,
                observation: self.observation,
                expansion: ExpansionLimits {
                    max_candidates: self.max_candidates,
                },
                meter: self.meter,
                emit: self.emit,
            },
            proof_bounds: self.proof_bounds.clone(),
        }
    }
}

/// The request of a refinement query: the retained checked closure that
/// declares the refinement, the refinement's node key and the concrete and
/// abstract subjects (FR-314's request of a refinement item).
pub struct RefinementQueryRequest<'a> {
    closure: &'a CheckedClosureHandle,
    refinement: NodeKey,
    concrete: RefinementQuerySubject<'a>,
    abstract_: RefinementQuerySubject<'a>,
}

impl<'a> RefinementQueryRequest<'a> {
    /// The request over the refinement `refinement` of `closure`.
    pub fn new(
        closure: &'a CheckedClosureHandle,
        refinement: NodeKey,
        concrete: RefinementQuerySubject<'a>,
        abstract_: RefinementQuerySubject<'a>,
    ) -> Self {
        Self {
            closure,
            refinement,
            concrete,
            abstract_,
        }
    }

    /// The exact refinement key selected when this request was constructed.
    pub fn refinement_key(&self) -> &NodeKey {
        &self.refinement
    }

    /// The number of declaration-order steps in the retained selected refinement.
    ///
    /// # Errors
    ///
    /// An existing encoding invariant fault if this request does not name a
    /// refinement of its retained package, or its count cannot fit the host.
    pub fn step_count(&self) -> Result<usize, SmtEncodingRefusal> {
        refinement_step_rows(self.closure.checked_package(), &self.refinement)
            .and_then(|count| usize::try_from(count).ok())
            .ok_or_else(|| {
                SmtEncodingRefusal::fault("the request names a refinement of its package")
            })
    }

    /// Assemble a certificate from CG FR-045's complete serialized Base/Step handoff.
    ///
    /// The selected retained refinement determines the required rows. Assembly
    /// has its own fresh byte/record budget; no failed result exposes a partial
    /// certificate. Present proof bytes are preserved without judging them.
    ///
    /// # Errors
    ///
    /// [`RefinementHandoffRefusal`] distinguishes malformed framing, row shape,
    /// configured limits/cancellation and a broken retained-request invariant.
    pub fn assemble_smt_certificate(
        &self,
        handoff: &[u8],
        limits: &CertificateCheckLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<RefinementSmtCertificate, RefinementHandoffRefusal> {
        handoff::assemble(self, handoff, limits, cancel)
    }

    /// Check a certificate against this retained request with FR-314's checker.
    ///
    /// The checker has its existing fresh budget, independent of assembly.
    /// No internal certificate-request type crosses this facade.
    ///
    /// No internal request bridge is available from this facade:
    ///
    /// ```compile_fail,E0599
    /// fn internal(request: &fsl_replay::RefinementQueryRequest<'_>) {
    ///     request.with_certificate_request(|_| ());
    /// }
    /// ```
    ///
    /// # Errors
    ///
    /// The native [`CertificateRejection`] identifies the first failed rule.
    pub fn check_smt_proof(
        &self,
        certificate: &RefinementSmtCertificate,
        limits: &CertificateCheckLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<SmtProofCheck, CertificateRejection> {
        crate::check_refinement_smt_proof(&self.smt_request(), certificate, limits, cancel)
    }

    /// The check entry's request: the retained package, the refinement and
    /// both subjects' bindings and limits.
    fn smt_request(&self) -> crate::RefinementSmtRequest<'_> {
        let package = self.closure.checked_package();
        let concrete = self.concrete.checked(package);
        let abstract_ = self.abstract_.checked(package);
        crate::RefinementSmtRequest {
            package,
            refinement: self.refinement.clone(),
            concrete: concrete.binding,
            concrete_limits: concrete.limits,
            abstract_: abstract_.binding,
            abstract_limits: abstract_.limits,
        }
    }
}

/// Which refinement query to encode.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum RefinementQueryKind {
    /// The initial query: every concrete initial state maps to an abstract
    /// initial state.
    Initial,
    /// The step query of the row at this zero-based position of the
    /// refinement node's `steps` array.
    Step {
        /// The row's position.
        row: u64,
    },
}

impl From<RefinementQueryKind> for smt::RefinementQueryKind {
    fn from(kind: RefinementQueryKind) -> Self {
        match kind {
            RefinementQueryKind::Initial => Self::Initial,
            RefinementQueryKind::Step { row } => Self::Step { row },
        }
    }
}

/// Encode the refinement query `kind` of `request` as an SMT-LIB 2 script in
/// FR-315's canonical printing.
///
/// # Errors
///
/// [`SmtEncodingRefusal`] as FR-315 names it; no script is written.
#[implements("FR-315-AC-6", "FR-315-AC-53", "FR-315-AC-56", "FR-492-AC-12")]
pub fn encode_refinement_query(
    request: &RefinementQueryRequest<'_>,
    kind: RefinementQueryKind,
) -> Result<Vec<u8>, SmtEncodingRefusal> {
    let package = request.closure.checked_package();
    let concrete = query_subject(package, &request.concrete);
    let abstract_ = query_subject(package, &request.abstract_);
    smt::encode_refinement_query(
        &RefinementCertificateRequest {
            package,
            refinement: request.refinement.clone(),
            concrete: &concrete,
            abstract_: &abstract_,
        },
        kind.into(),
    )
}

/// Build the producer's query subject from the retained package and facade inputs.
#[implements("FR-315-AC-6")]
fn query_subject<'a>(
    package: &'a CheckedPackage,
    subject: &RefinementQuerySubject<'a>,
) -> ModelSubject<'a> {
    ModelSubject {
        simulation: ModelSimulationRequest {
            input: ModelCheckInput::source(package),
            packages: subject.packages,
            normalization: subject.normalization,
            snapshots: subject.snapshots,
            initial: subject.initial.clone(),
            universes: subject
                .universes
                .iter()
                .map(|universe| PopulationUniverse {
                    population: universe.population.clone(),
                    keys: universe.keys.clone(),
                })
                .collect(),
            observation: subject.observation,
            expansion: ExpansionLimits {
                max_candidates: subject.max_candidates,
            },
            meter: subject.meter,
            emit: subject.emit,
        },
        proof_bounds: Vec::new(),
    }
}

/// Why [`CheckedClosureHandle::refinement_node_key`] gave no key.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum RefinementKeyRefusal {
    /// The closure declares nothing named `name`.
    #[error("the closure declares no refinement named {name}")]
    UnknownName {
        /// The requested declared name.
        name: String,
    },
    /// `name` is declared, but it is a state clause and not a refinement.
    #[error("{name} is declared, but not as a refinement")]
    NotARefinement {
        /// The requested declared name.
        name: String,
    },
    /// The named refinement has no emitted node.
    #[error("the refinement does not emit: {invariant}")]
    NotEmitted {
        /// The broken invariant.
        invariant: &'static str,
    },
}

impl CheckedClosureHandle {
    /// The node key of the refinement declared as `name`, resolved from the
    /// closure.
    ///
    /// # Errors
    ///
    /// [`RefinementKeyRefusal`] for a name the closure does not declare, a
    /// name declared as another kind, or a refinement with no emitted node.
    pub fn refinement_node_key(&self, name: &str) -> Result<NodeKey, RefinementKeyRefusal> {
        use filament_checked::model::refinement::RefinementEmissionFailure;
        let graph = self.checked_package().checker_record();
        let Some(refinement) = graph
            .checked()
            .refinements()
            .iter()
            .find(|refinement| refinement.name() == name)
        else {
            return Err(if graph.checked().state_clause(name).is_some() {
                RefinementKeyRefusal::NotARefinement {
                    name: name.to_owned(),
                }
            } else {
                RefinementKeyRefusal::UnknownName {
                    name: name.to_owned(),
                }
            });
        };
        refinement
            .emission()
            .map(|emission| emission.identity().clone())
            .map_err(|error| RefinementKeyRefusal::NotEmitted {
                invariant: match error {
                    RefinementEmissionFailure::MissingSubject => {
                        "the refinement selects its model subjects"
                    }
                    RefinementEmissionFailure::MissingRows => {
                        "the refinement rows are lowered to node keys"
                    }
                    _ => "the refinement emits its V2 body",
                },
            })
    }
}
