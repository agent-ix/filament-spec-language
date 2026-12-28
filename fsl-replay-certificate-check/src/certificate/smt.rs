// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-314 (ADR-018 PC-6, LA-3): the SMT proof certificate of a refinement's
//! per-step simulation obligations, and [`check_refinement_smt_proof`], the
//! core's check of it.
//!
//! The checker reads nothing from the solver but the certificate. It applies
//! FR-314's rules in this order, each to the base part and then to the step
//! parts in row order before the next rule, and reports the first that
//! fails:
//!
//! 1. `ShapeMismatch`: the certificate holds fewer or more step parts than
//!    the refinement has step rows;
//! 2. `QueryMismatch`: a carried query differs, byte for byte, from the one
//!    FR-315 encodes for its part; a row whose query FR-315 refuses has no
//!    expected query, and its part is neither compared nor checked, and a
//!    refused initial query rejects the base part;
//! 3. the proof rules of [`alethe`](super::alethe): `Malformed`,
//!    `NotRefutation` for a proof of no command, `ProofStepInvalid`, then
//!    `NotRefutation` for a last command that does not conclude the empty
//!    clause;
//! 4. `Unverifiable` at the first command whose rule is unchecked, or
//!    `Unencodable` at a refused part that precedes it.
//!
//! Every byte of a carried query and proof and of an expected query is
//! counted against `max_certificate_bytes`, and every command, premise or
//! discharge entry and metered local-rule term node against
//! `max_certificate_edges` before the check it pays for;
//! the route's cancellation is polled at every count.

use std::cell::Cell;

#[path = "../smt/independent_query/mod.rs"]
mod independent_query;
use independent_query::{
    encode_authored_queries, encode_refinement_query, encode_smt_query, AuthoredQueries,
    AuthoredQueryFailure,
};

use filament_checked::model::temporal::Activation;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_checked::model::temporal::TemporalProfile;
use filament_contract_model::CheckedPackageV2;
use filament_exact::NodeKey;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::fairness::PropertyForm;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::automaton::BoundedKind;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::smt::{
    RefinementCertificateRequest, RefinementQueryKind, SmtEncodingRefusal, SmtItem, SmtQueryKind,
};
use fsl_package_base::CheckedPackage;
use ix_trace_rs::implements;

use super::alethe::{read_proof, read_query, Interrupt, Proof, ProofOutcome, Query, Reading};

#[cfg(feature = "test-support")]
#[path = "smt/qualification.rs"]
pub mod qualification;
use super::closure::CertificateRejection;
use super::exact_ops::{self, LentRoute, Settle as _};
use super::zone_certificate::CertificateCheckLimits;
use super::{CertificateLocus, CertificateRule, QueryPart};
use crate::certificate::closure::CertificateRequest;
use crate::certificate::subject::{
    own_item_clause, CheckedSubject, OwnClause, SubjectBinding, SubjectPackage, SubjectRunLimits,
};
use fsl_foundation::stop_record::NotAStop;
use fsl_replay_base::model_check::item::{CheckItem, ItemRefusal};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

/// The bases an SMT backend may report for a temporal proof (FR-127).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SmtProofBasis {
    /// A bounded unrolling closed at or beyond the item's horizon.
    BoundedComplete {
        /// Number of transitions unrolled.
        depth: u64,
    },
    /// A checked induction base and step at this depth.
    Inductive {
        /// Number of transitions used in the base and step.
        depth: u64,
    },
}

impl SmtProofBasis {
    /// The terminal-record basis corresponding to this SMT basis.
    #[must_use]
    pub const fn proof_basis(self) -> fsl_replay_base::proof_result::ProofBasis {
        match self {
            Self::BoundedComplete { depth } => {
                fsl_replay_base::proof_result::ProofBasis::BoundedComplete { depth }
            }
            Self::Inductive { depth } => {
                fsl_replay_base::proof_result::ProofBasis::Inductive { depth }
            }
        }
    }
}

/// What the SMT backend hands FR-127 for a temporal proof.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SmtProofOutcome {
    /// The proof basis reported by the backend.
    pub basis: SmtProofBasis,
    /// The solver certificate, when the backend returned one.
    pub certificate: Option<SmtProofCertificate>,
}

/// The proof format of an SMT proof certificate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProofFormat {
    /// cvc5's Alethe proof format.
    Alethe,
}

/// One refuted query: the SMT-LIB 2 script and the solver's refutation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RefutedQuery {
    /// The SMT-LIB 2 script, in FR-315's canonical printing.
    pub query: Vec<u8>,
    /// The solver's refutation in the certificate's format.
    pub proof: Vec<u8>,
}

/// The paired Alethe evidence for authored Integer induction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AuthoredInductionSmtCertificate {
    /// Refutation of the Base, coverage, and rank-floor violation disjunction.
    pub base: RefutedQuery,
    /// Refutation of the Step and rank-descent violation disjunction.
    pub step: RefutedQuery,
}

/// Check the refutations against the independently rebuilt FR-1064 obligations
/// at the requested occurrence in the original strictly admitted package.
///
/// # Errors
/// Selection is missing or ambiguous, a carried query differs, or a proof
/// fails the checker rules.
#[implements("FR-1051-AC-20", "FR-621-AC-48")]
pub fn check_authored_induction_smt_proof(
    package: &CheckedPackageV2,
    occurrence: &OccurrenceKey,
    certificate: &AuthoredInductionSmtCertificate,
    limits: &CertificateCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<SmtProofCheck, CertificateRejection> {
    check_authored_induction_proof_with(certificate, limits, exec, |route| {
        encode_authored_queries(package, occurrence, route)
    })
}

/// Independently check both exact authored-induction refutations.
///
/// The caller must strictly admit the original package bytes and join both
/// original sidecars after authenticating their identities against the
/// certificate scope. The package view must retain those bytes and witnesses.
///
/// # Errors
/// Rejects a mismatched selection, canonical query or checked proof part.
/// Missing package bytes or sidecar witnesses leave the obligation unencodable.
#[implements("FR-621-AC-51")]
pub fn check_exact_authored_induction_smt_proof(
    package: &fsl_package_read::BarePackage<'_>,
    occurrence: &OccurrenceKey,
    certificate: &AuthoredInductionSmtCertificate,
    limits: &CertificateCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<SmtProofCheck, CertificateRejection> {
    check_authored_induction_proof_with(certificate, limits, exec, |route| {
        route.bounds().poll()?;
        if package.canonical_bytes().is_none() {
            return Err(AuthoredQueryFailure::Unencodable);
        }
        independent_query::encode_exact_authored_queries(package, occurrence, route)
    })
}

/// Independently check the exact authored-induction qualification candidate.
///
/// # Errors
/// Rejects any mismatched selection, canonical query, or checked proof part.
#[cfg(feature = "test-support")]
pub fn check_exact_authored_induction_candidate_proof(
    package: &fsl_package_read::BarePackage<'_>,
    occurrence: &OccurrenceKey,
    certificate: &AuthoredInductionSmtCertificate,
    limits: &CertificateCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<SmtProofCheck, CertificateRejection> {
    check_authored_induction_proof_with(certificate, limits, exec, |route| {
        independent_query::encode_exact_authored_queries(package, occurrence, route)
    })
}

fn check_authored_induction_proof_with(
    certificate: &AuthoredInductionSmtCertificate,
    limits: &CertificateCheckLimits,
    exec: &mut EvalContext<'_>,
    reconstruct: impl FnOnce(&dyn exact_ops::Route) -> Result<AuthoredQueries, AuthoredQueryFailure>,
) -> Result<SmtProofCheck, CertificateRejection> {
    let budget = Budget {
        limits: *limits,
        bytes: Cell::new(0),
        edges: Cell::new(0),
        exec: LentRoute::new(exec),
    };
    let check = || {
        let base = QueryPart::Base;
        let expected = reconstruct(&budget.exec).map_err(|failure| match failure {
            AuthoredQueryFailure::Selection => reject(
                CertificateRule::ShapeMismatch,
                CertificateLocus::Query { part: base },
            ),
            AuthoredQueryFailure::Unencodable => {
                Halt::Check(SmtProofCheck::Unencodable { part: base })
            }
            AuthoredQueryFailure::Stopped(stop) => budget.kernel(stop),
        })?;
        let mut parts = Vec::with_capacity(2);
        for (part, expected, carried) in [
            (base, expected.parts[0].as_slice(), &certificate.base),
            (
                QueryPart::Step { row: None },
                expected.parts[1].as_slice(),
                &certificate.step,
            ),
        ] {
            budget.poll()?;
            budget.bytes(expected.len())?;
            budget.bytes(carried.query.len())?;
            if expected != carried.query {
                return Err(reject(
                    CertificateRule::QueryMismatch,
                    CertificateLocus::Query { part },
                ));
            }
            let query = read_query(expected, &budget.exec)
                .map_err(|stop| budget.kernel(stop))?
                .ok_or_else(|| proof_fault("a printed authored induction query reads back"))?;
            parts.push(Part {
                part,
                carried,
                query: Some(query),
            });
        }
        check_proofs(&parts, &budget)
    };
    match check() {
        Ok(check) | Err(Halt::Check(check)) => Ok(check),
        Err(Halt::Rejected(rejection)) => Err(rejection),
    }
}

/// A refinement's per-step simulation obligations (FSpec FR-468): the
/// refuted initial query and one refuted step query per step row, in
/// declaration order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RefinementSmtCertificate {
    /// The proofs' format.
    pub format: ProofFormat,
    /// The initial query's part.
    pub base: RefutedQuery,
    /// One part per step row.
    pub steps: Vec<RefutedQuery>,
}

/// A temporal model check's bounded-complete or inductive proof (FR-314).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SmtProofCertificate {
    /// One refutation of the bounded unrolling query.
    BoundedComplete {
        /// The proof format.
        format: ProofFormat,
        /// The bounded unrolling query and its refutation.
        unrolling: RefutedQuery,
    },
    /// Refutations of the induction base and step queries.
    Inductive {
        /// The proof format.
        format: ProofFormat,
        /// The induction base query and its refutation.
        base: RefutedQuery,
        /// The induction step query and its refutation.
        step: RefutedQuery,
    },
}

/// What an SMT proof check that rejects nothing returns (FR-314).
#[derive(Debug)]
pub enum SmtProofCheck {
    /// The original native query constructor failed physically.
    NativeConstruction(fsl_eval::simulation::ExpansionFailure),
    /// Every proof refutes its query with checked rules alone.
    Verified,
    /// No rule rejects, and the command numbered `step` of `part`'s proof
    /// is the first whose rule is unchecked.
    Unverifiable {
        /// The part.
        part: QueryPart,
        /// The command's number in the part's proof.
        step: u64,
    },
    /// No rule rejects, and FR-315 refuses to encode the query of `part`.
    Unencodable {
        /// The part.
        part: QueryPart,
    },
    /// A limit was reached or the check was cancelled.
    Stopped(IncompleteCause),
    /// A semantic or physical kernel stop, which has no portable record,
    /// carried unchanged.
    Kernel(filament_exact::Stop),
    /// FR-315 faulted rebuilding a query, or the checker broke an
    /// invariant of its own.
    Fault(InternalFault),
}

/// Why the check ended before its verdict.
pub(crate) enum Halt {
    Rejected(CertificateRejection),
    Check(SmtProofCheck),
}

impl From<CertificateRejection> for Halt {
    fn from(rejection: CertificateRejection) -> Self {
        Self::Rejected(rejection)
    }
}

fn reject(rule: CertificateRule, at: CertificateLocus) -> Halt {
    Halt::Rejected(CertificateRejection { rule, at })
}

/// The two certificate budgets and the route's execution context, lent
/// for the encoder's model calls.
struct Budget<'m, 'b> {
    limits: CertificateCheckLimits,
    bytes: Cell<u64>,
    edges: Cell<u64>,
    exec: LentRoute<'m, 'b>,
}

impl Budget<'_, '_> {
    /// A kernel stop: the route's record of a limit, cancellation or
    /// deadline stops the check; a semantic or physical stop is carried
    /// unchanged.
    fn kernel(&self, stop: filament_exact::Stop) -> Halt {
        Halt::Check(match self.exec.record(stop) {
            Ok(record) => SmtProofCheck::Stopped(exact_ops::stopped_cause(record)),
            Err(NotAStop(stop)) => SmtProofCheck::Kernel(stop),
        })
    }

    /// The bounded context's stop when a proof operation is interrupted.
    fn interrupted(&self, interrupt: Interrupt) -> Halt {
        match interrupt {
            Interrupt::Stopped(stop) => self.kernel(stop),
        }
    }

    fn poll(&self) -> Result<(), Halt> {
        self.exec.poll_route().map_err(|record| {
            Halt::Check(SmtProofCheck::Stopped(
                crate::certificate::exact_ops::stopped_cause(record),
            ))
        })
    }

    fn admit(
        &self,
        counter: &Cell<u64>,
        limit: ModelCheckLimit,
        value: u64,
        count: u128,
    ) -> Result<(), Halt> {
        self.poll()?;
        let total = u128::from(counter.get()).saturating_add(count);
        if total > u128::from(value) {
            return Err(Halt::Check(SmtProofCheck::Stopped(
                IncompleteCause::Stopped {
                    stop: Box::new(limit.stop_record(
                        value,
                        Some(fsl_foundation::stop_record::StopNeeded {
                            amount: filament_exact::Needed::from_size(total),
                            unit: fsl_foundation::stop_record::StopUnit::Count,
                        }),
                    )),
                },
            )));
        }
        counter.set(total as u64);
        Ok(())
    }

    fn bytes(&self, count: usize) -> Result<(), Halt> {
        self.admit(
            &self.bytes,
            ModelCheckLimit::CertificateMaxBytes,
            self.limits.max_certificate_bytes,
            count as u128,
        )
    }

    fn edges(&self, count: u128) -> Result<(), Halt> {
        self.admit(
            &self.edges,
            ModelCheckLimit::CertificateMaxEdges,
            self.limits.max_certificate_edges,
            count,
        )
    }
}

/// One part of the certificate, with what the checker learned of it.
struct Part<'c> {
    part: QueryPart,
    carried: &'c RefutedQuery,
    /// The expected query, read; `None` for a part FR-315 refuses.
    query: Option<Query>,
}

/// FR-314's refinement item as its check entry takes it (FR-1051 "No
/// producer objects"): the checked package that declares the refinement,
/// the refinement's node key (FSpec FR-375), and each subject's binding and
/// limits as plain data. The checker reads both subjects' model input from
/// `package` itself and builds FR-315's encoder request from them.
pub struct RefinementSmtRequest<'a> {
    /// The recompiled package that declares the refinement.
    pub package: &'a CheckedPackage,
    /// The refinement's node key.
    pub refinement: NodeKey,
    /// The concrete subject's binding.
    pub concrete: SubjectBinding<'a>,
    /// The limits the concrete subject's model system runs under.
    pub concrete_limits: SubjectRunLimits,
    /// The abstract subject's binding.
    pub abstract_: SubjectBinding<'a>,
    /// The limits the abstract subject's model system runs under.
    pub abstract_limits: SubjectRunLimits,
}

impl<'a> RefinementSmtRequest<'a> {
    /// Run `body` with FR-315's encoder request over the checker's own
    /// subjects: each one's model input read from `package`. The encoder
    /// reads no proof bound, so the subjects carry none.
    pub(crate) fn with_certificate_request<T>(
        &self,
        body: impl FnOnce(&RefinementCertificateRequest<'_>) -> T,
    ) -> T {
        let subject =
            |binding: &SubjectBinding<'a>, limits: SubjectRunLimits| -> ModelSubject<'a> {
                ModelSubject {
                    simulation: crate::certificate::subject::subject_simulation(&CheckedSubject {
                        package: SubjectPackage::Source {
                            package: self.package,
                            read: None,
                        },
                        binding: binding.clone(),
                        limits,
                        proof_bounds: Vec::new(),
                        expansions: Default::default(),
                        reference_budget: None,
                    }),
                    proof_bounds: Vec::new(),
                }
            };
        let concrete = subject(&self.concrete, self.concrete_limits);
        let abstract_ = subject(&self.abstract_, self.abstract_limits);
        body(&RefinementCertificateRequest {
            package: self.package,
            refinement: self.refinement.clone(),
            concrete: &concrete,
            abstract_: &abstract_,
        })
    }
}

/// Check `certificate` for the refinement item `request` (FR-314
/// "Refinement certificates").
///
/// # Errors
///
/// [`CertificateRejection`] naming the first rule that fails and its part,
/// or the proof command at which it fails.
#[implements("FR-314-AC-4", "FR-314-AC-5", "FR-314-AC-17")]
pub fn check_refinement_smt_proof(
    request: &RefinementSmtRequest<'_>,
    certificate: &RefinementSmtCertificate,
    limits: &CertificateCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<SmtProofCheck, CertificateRejection> {
    let budget = Budget {
        limits: *limits,
        bytes: Cell::new(0),
        edges: Cell::new(0),
        exec: LentRoute::new(exec),
    };
    match budget
        .poll()
        .and_then(|()| request.with_certificate_request(|inner| check(inner, certificate, &budget)))
    {
        Ok(check) => Ok(check),
        Err(Halt::Check(check)) => Ok(check),
        Err(Halt::Rejected(rejection)) => Err(rejection),
    }
}

/// Check a temporal model-check certificate against FR-315's rebuilt query.
/// The request is re-used from FR-338 so the subject, item and encoding
/// limits have one canonical representation.
#[implements("FR-314-AC-1", "FR-314-AC-5")]
#[implements("FR-1051-AC-4")]
pub fn check_smt_proof(
    request: &CertificateRequest<'_>,
    basis: &SmtProofBasis,
    certificate: &SmtProofCertificate,
    limits: &CertificateCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<SmtProofCheck, CertificateRejection> {
    let budget = Budget {
        limits: *limits,
        bytes: Cell::new(0),
        edges: Cell::new(0),
        exec: LentRoute::new(exec),
    };
    match budget
        .poll()
        .and_then(|()| check_temporal(request, basis, certificate, &budget))
    {
        Ok(check) => Ok(check),
        Err(Halt::Check(check)) => Ok(check),
        Err(Halt::Rejected(rejection)) => Err(rejection),
    }
}

/// Validate the bounded-complete basis before any certificate work. FR-127
/// uses this for outcomes without a certificate as well, so an inadequate
/// horizon cannot become an uncertified proof.
///
/// # Errors
///
/// The route's stop reading the item's clause, unchanged; inside it, the
/// [`CertificateRejection`] of an inadequate basis.
#[doc(hidden)]
pub fn validate_smt_proof_basis(
    request: &CertificateRequest<'_>,
    basis: &SmtProofBasis,
    ctx: &EvalContext<'_>,
) -> Result<Result<(), CertificateRejection>, fsl_foundation::stop_record::StopRecord> {
    // Deadlock freedom has no clause and an induction query.
    if matches!(basis, SmtProofBasis::Inductive { .. })
        && matches!(request.item, CheckItem::DeadlockFreedom)
    {
        return Ok(Ok(()));
    }
    let clause = match own_item_clause(&request.subject.package, &request.item, ctx) {
        Ok(clause) => clause,
        Err(ItemRefusal::Stopped(stop)) => return Err(stop),
        Err(_) => None,
    };
    Ok(validate_basis(
        clause.as_ref().map(OwnClause::clause),
        basis,
    ))
}

/// [`validate_smt_proof_basis`] over the checker's own `clause`, `None` for an
/// item that is no clause of the checked package.
fn validate_basis(
    clause: Option<&CheckedTemporalClause>,
    basis: &SmtProofBasis,
) -> Result<(), CertificateRejection> {
    let depth = match basis {
        SmtProofBasis::BoundedComplete { depth } => depth,
        SmtProofBasis::Inductive { .. } => {
            return if clause.is_some_and(has_induction_query) {
                Ok(())
            } else {
                Err(CertificateRejection {
                    rule: CertificateRule::ShapeMismatch,
                    at: CertificateLocus::Query {
                        part: QueryPart::Base,
                    },
                })
            };
        }
    };
    let Some(clause) = clause else {
        return Err(CertificateRejection {
            rule: CertificateRule::ShapeMismatch,
            at: CertificateLocus::Query {
                part: QueryPart::Unrolling,
            },
        });
    };
    let evaluator_clause = clause;
    let horizon =
        super::automaton::shape::bounded_shape(evaluator_clause).map(|(_, upper, _)| upper);
    if clause.profile() != TemporalProfile::EventPositionFalseExtension
        || !matches!(clause.activation(), Activation::Origin)
        || horizon.is_none_or(|horizon| *depth < horizon)
    {
        return Err(CertificateRejection {
            rule: CertificateRule::ShapeMismatch,
            at: CertificateLocus::Query {
                part: QueryPart::Unrolling,
            },
        });
    }
    Ok(())
}

/// Whether FR-315 writes induction queries for `clause`: not for a liveness
/// clause, nor for a bounded clause other than a bounded `eventually` under
/// `on each`.
#[implements("FR-315-AC-4")]
fn has_induction_query(clause: &CheckedTemporalClause) -> bool {
    match clause.property_form() {
        None | Some(PropertyForm::Liveness) => false,
        Some(PropertyForm::BoundedMltl) => {
            matches!(clause.activation(), Activation::Each { guarded: false })
                && matches!(
                    super::automaton::shape::closure_shape(clause),
                    Some((BoundedKind::Eventually, _, _))
                )
        }
        Some(_) => clause.profile() == TemporalProfile::InfiniteTrace,
    }
}

fn check_temporal(
    request: &CertificateRequest<'_>,
    basis: &SmtProofBasis,
    certificate: &SmtProofCertificate,
    budget: &Budget<'_, '_>,
) -> Result<SmtProofCheck, Halt> {
    // FR-1051 "No producer objects": the subject and the clause are the
    // checker's own, read from the checked package; a clause the package
    // does not list is no clause item of it, so its shape mismatches.
    let subject = crate::certificate::subject::subject_model(&request.subject, &budget.exec)
        .map_err(|stop| budget.kernel(stop))?;
    let clause = match own_item_clause(&request.subject.package, &request.item, &budget.exec) {
        Ok(clause) => clause,
        Err(ItemRefusal::Stopped(stop)) => {
            return Err(Halt::Check(SmtProofCheck::Stopped(
                exact_ops::stopped_cause(Box::new(stop)),
            )))
        }
        Err(_) => None,
    };
    let (format, carried): (ProofFormat, Vec<(QueryPart, SmtQueryKind, &RefutedQuery)>) =
        match (basis, certificate) {
            (
                SmtProofBasis::BoundedComplete { depth },
                SmtProofCertificate::BoundedComplete { format, unrolling },
            ) => {
                validate_basis(clause.as_ref().map(OwnClause::clause), basis)
                    .map_err(Halt::Rejected)?;
                (
                    *format,
                    vec![(
                        QueryPart::Unrolling,
                        SmtQueryKind::Unrolling { depth: *depth },
                        unrolling,
                    )],
                )
            }
            (
                SmtProofBasis::Inductive { depth },
                SmtProofCertificate::Inductive { format, base, step },
            ) => (
                *format,
                vec![
                    (
                        QueryPart::Base,
                        SmtQueryKind::InductionBase { depth: *depth },
                        base,
                    ),
                    (
                        QueryPart::Step { row: None },
                        SmtQueryKind::InductionStep { depth: *depth },
                        step,
                    ),
                ],
            ),
            (SmtProofBasis::BoundedComplete { .. }, _) => {
                return Err(reject(
                    CertificateRule::ShapeMismatch,
                    CertificateLocus::Query {
                        part: QueryPart::Unrolling,
                    },
                ));
            }
            (SmtProofBasis::Inductive { .. }, _) => {
                return Err(reject(
                    CertificateRule::ShapeMismatch,
                    CertificateLocus::Query {
                        part: QueryPart::Base,
                    },
                ));
            }
        };
    let ProofFormat::Alethe = format;
    let item = match (&request.item, &clause) {
        (CheckItem::Clause { .. }, Some(clause)) => SmtItem::Clause(clause.clause()),
        (CheckItem::DeadlockFreedom, _) => SmtItem::DeadlockFreedom,
        _ => {
            return Err(reject(
                CertificateRule::ShapeMismatch,
                CertificateLocus::Query { part: carried[0].0 },
            ));
        }
    };
    let mut parts = Vec::with_capacity(carried.len());
    for (part, kind, carried) in carried {
        budget.poll()?;
        let encoded = budget
            .exec
            .eval(|ctx| encode_smt_query(&subject, item, kind, &request.smt_encoding, ctx));
        let expected = match encoded {
            Ok(expected) => expected,
            Err(SmtEncodingRefusal::Refused(_)) => {
                return Err(reject(
                    CertificateRule::QueryMismatch,
                    CertificateLocus::Query { part },
                ));
            }
            Err(SmtEncodingRefusal::Allocation { requested }) => {
                return Err(Halt::Check(SmtProofCheck::NativeConstruction(
                    fsl_eval::simulation::ExpansionFailure::allocation(requested),
                )));
            }
            Err(SmtEncodingRefusal::Fault(fault)) => {
                return Err(Halt::Check(SmtProofCheck::Fault(fault)));
            }
            Err(SmtEncodingRefusal::Stopped(stop)) => {
                return Err(Halt::Check(SmtProofCheck::Stopped(
                    exact_ops::stopped_cause(Box::new(stop)),
                )))
            }
        };
        budget.bytes(expected.len())?;
        budget.bytes(carried.query.len())?;
        if expected != carried.query {
            return Err(reject(
                CertificateRule::QueryMismatch,
                CertificateLocus::Query { part },
            ));
        }
        let query = read_query(&expected, &budget.exec)
            .map_err(|stop| budget.kernel(stop))?
            .ok_or_else(|| proof_fault("a printed query reads back"))?;
        parts.push(Part {
            part,
            carried,
            query: Some(query),
        });
    }
    check_proofs(&parts, budget)
}

fn check(
    request: &RefinementCertificateRequest<'_>,
    certificate: &RefinementSmtCertificate,
    budget: &Budget<'_, '_>,
) -> Result<SmtProofCheck, Halt> {
    let ProofFormat::Alethe = certificate.format;
    // Rule 1: the shape.
    let rows = step_rows(request)?;
    let present = u64::try_from(certificate.steps.len()).unwrap_or(u64::MAX);
    if present != rows {
        return Err(reject(
            CertificateRule::ShapeMismatch,
            CertificateLocus::Query {
                part: QueryPart::Step {
                    row: Some(present.min(rows)),
                },
            },
        ));
    }
    // Rule 2: each carried query is the expected one.
    let kinds = std::iter::once((QueryPart::Base, RefinementQueryKind::Initial)).chain(
        (0..rows).map(|row| {
            (
                QueryPart::Step { row: Some(row) },
                RefinementQueryKind::Step { row },
            )
        }),
    );
    let carried = std::iter::once(&certificate.base).chain(&certificate.steps);
    let mut parts = Vec::with_capacity(certificate.steps.len() + 1);
    for ((part, kind), carried) in kinds.zip(carried) {
        budget.poll()?;
        let encoded = budget
            .exec
            .eval(|ctx| encode_refinement_query(request, kind, ctx));
        let query = match encoded {
            Ok(expected) => {
                budget.bytes(expected.len())?;
                budget.bytes(carried.query.len())?;
                if carried.query != expected {
                    return Err(reject(
                        CertificateRule::QueryMismatch,
                        CertificateLocus::Query { part },
                    ));
                }
                Some(
                    read_query(&expected, &budget.exec)
                        .map_err(|stop| budget.kernel(stop))?
                        .ok_or_else(|| proof_fault("a printed query reads back"))?,
                )
            }
            // A refused row has no expected query (FR-315 "Refinement
            // queries"); a refused initial query rejects the base part
            // `QueryMismatch`, as FR-314 rejects any part FR-315 prints no
            // query for.
            Err(SmtEncodingRefusal::Refused(_)) if part == QueryPart::Base => {
                return Err(reject(
                    CertificateRule::QueryMismatch,
                    CertificateLocus::Query { part },
                ));
            }
            Err(SmtEncodingRefusal::Refused(_)) => None,
            Err(SmtEncodingRefusal::Allocation { requested }) => {
                return Err(Halt::Check(SmtProofCheck::NativeConstruction(
                    fsl_eval::simulation::ExpansionFailure::allocation(requested),
                )));
            }
            Err(SmtEncodingRefusal::Fault(fault)) => {
                return Err(Halt::Check(SmtProofCheck::Fault(fault)));
            }
            Err(SmtEncodingRefusal::Stopped(stop)) => {
                return Err(Halt::Check(SmtProofCheck::Stopped(
                    exact_ops::stopped_cause(Box::new(stop)),
                )))
            }
        };
        parts.push(Part {
            part,
            carried,
            query,
        });
    }
    check_proofs(&parts, budget)
}

fn check_proofs(parts: &[Part<'_>], budget: &Budget<'_, '_>) -> Result<SmtProofCheck, Halt> {
    // Rule 3: the proofs, rule by rule across the parts.
    let mut proofs: Vec<(QueryPart, &Query, Proof)> = Vec::new();
    for part in parts {
        let Some(query) = &part.query else { continue };
        budget.bytes(part.carried.proof.len())?;
        let read = budget
            .exec
            .read(|ctx| read_proof(&part.carried.proof, query, ctx));
        let read = match read {
            Reading::Read(proof) => Some(proof),
            Reading::Malformed => None,
            Reading::Interrupted(interrupt) => {
                return Err(budget.interrupted(interrupt));
            }
        };
        let Some(proof) = read else {
            return Err(reject(
                CertificateRule::Malformed,
                CertificateLocus::Query { part: part.part },
            ));
        };
        budget.edges(proof.edges())?;
        proofs.push((part.part, query, proof));
    }
    if let Some((part, _, _)) = proofs.iter().find(|(_, _, proof)| proof.len() == 0) {
        return Err(reject(
            CertificateRule::NotRefutation,
            CertificateLocus::Query { part: *part },
        ));
    }
    for (part, query, proof) in &proofs {
        let invalid = budget.exec.read(|ctx| proof.invalid_step(query, ctx));
        let invalid = match invalid {
            Ok(invalid) => invalid,
            Err(interrupt) => {
                return Err(budget.interrupted(interrupt));
            }
        };
        if let Some(index) = invalid {
            return Err(reject(
                CertificateRule::ProofStepInvalid,
                CertificateLocus::ProofStep { part: *part, index },
            ));
        }
    }
    for (part, _, proof) in &proofs {
        if let Some(index) = proof.not_refutation() {
            return Err(reject(
                CertificateRule::NotRefutation,
                CertificateLocus::ProofStep { part: *part, index },
            ));
        }
    }
    // Rule 4: the first unchecked command or refused part.
    let mut checked = proofs.iter();
    for part in parts {
        if part.query.is_none() {
            return Ok(SmtProofCheck::Unencodable { part: part.part });
        }
        let Some((_, query, proof)) = checked.next() else {
            return Err(proof_fault("every encodable part has a proof"));
        };
        let outcome = budget.exec.read(|ctx| proof.outcome(query, ctx));
        let outcome = match outcome {
            Ok(outcome) => outcome,
            Err(interrupt) => {
                return Err(budget.interrupted(interrupt));
            }
        };
        if let ProofOutcome::Unverifiable { step } = outcome {
            return Ok(SmtProofCheck::Unverifiable {
                part: part.part,
                step,
            });
        }
    }
    Ok(SmtProofCheck::Verified)
}

/// The number of step rows of the refinement `request` names.
#[implements("FR-492-AC-8", "FR-492-AC-9", "FR-492-AC-13")]
fn step_rows(request: &RefinementCertificateRequest<'_>) -> Result<u64, Halt> {
    request
        .package
        .checker_record()
        .refinement_emitting(&request.refinement)
        .map(|(refinement, _)| refinement)
        .and_then(|refinement| u64::try_from(refinement.steps().len()).ok())
        .ok_or_else(|| proof_fault("the request names a refinement of its package"))
}

/// Builds an SMT proof-check fault.
fn proof_fault(invariant: &'static str) -> Halt {
    Halt::Check(SmtProofCheck::Fault(crate::fault::identity(
        "smt-proof-check",
        invariant,
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn check_unrolling(
        query: Vec<u8>,
        proof: Vec<u8>,
        limits: CertificateCheckLimits,
    ) -> Result<SmtProofCheck, CertificateRejection> {
        let root = crate::exec_fixture::Root::new();
        let mut exec = root.ctx();
        let parsed = read_query(&query, &exec).unwrap().unwrap();
        let carried = RefutedQuery { query, proof };
        let budget = Budget {
            limits,
            bytes: Cell::new(0),
            edges: Cell::new(0),
            exec: LentRoute::new(&mut exec),
        };
        let part = Part {
            part: QueryPart::Unrolling,
            carried: &carried,
            query: Some(parsed),
        };
        match check_proofs(&[part], &budget) {
            Ok(check) | Err(Halt::Check(check)) => Ok(check),
            Err(Halt::Rejected(rejection)) => Err(rejection),
        }
    }

    #[trace("TC-893", "FR-314-AC-21")]
    #[test]
    fn compound_rewrite_consumes_expanded_edges_before_checking() {
        let query = b"(set-logic QF_LIA) (declare-const x Int) (declare-const b Bool)
                     (assert (= (! (+ x 1) :named @k) x))
                     (assert b) (assert (not b)) (check-sat)";
        let check = |increment, max_certificate_edges| {
            let proof = format!(
                r#"(step s (cl (= (<= x @k) (not (>= x (+ @k {increment})))))
                            :rule rare_rewrite :args ("arith-leq-norm" x @k))
                    (assume a b) (assume n (not b))
                    (step r (cl) :rule resolution :premises (a n))"#,
            );
            check_unrolling(
                query.to_vec(),
                proof.into_bytes(),
                CertificateCheckLimits {
                    max_certificate_edges,
                    ..CertificateCheckLimits::default()
                },
            )
        };
        // Four commands and two premise edges. The expanded conclusion
        // has 14 nodes, and the rewrite's three arguments have five.
        let exact = 25;
        assert!(matches!(check(1, exact), Ok(SmtProofCheck::Verified)));
        for increment in [1, 2] {
            assert!(matches!(
                check(increment, exact - 1),
                Ok(SmtProofCheck::Stopped(IncompleteCause::Stopped { stop }))
                    if stop.setting == Some(ModelCheckLimit::CertificateMaxEdges.setting())
                        && stop.bound == Some(exact - 1)
                        && stop.needed.as_ref().is_some_and(|need| need.amount == filament_exact::Needed::Exact(exact))
            ));
        }
        assert!(matches!(
            check(2, exact),
            Err(CertificateRejection {
                rule: CertificateRule::ProofStepInvalid,
                at: CertificateLocus::ProofStep {
                    part: QueryPart::Unrolling,
                    index: 0
                }
            })
        ));
    }

    #[trace("TC-893", "FR-314-AC-27")]
    #[test]
    fn captured_boolean_rules_stop_before_judgment_when_one_edge_short() {
        let query = b"(set-logic QF_LIA)
                      (declare-const x Int) (declare-const y Int) (declare-const z Int)
                      (declare-const b Bool) (declare-const q Bool)
                      (assert (! (= x y) :named @guard))
                      (assert b) (assert (not b)) (check-sat)";
        // Four commands and two premise edges in each case. After expanding
        // @guard, the ITE conclusion has 12 nodes and its arguments have five.
        // The OR and Boolean equality conclusions have seven and ten nodes.
        for (rule, valid, wrong, exact) in [
            (
                r#"rare_rewrite :args ("ite-then-true" @guard q)"#,
                "(= (ite @guard true q) (or @guard q))",
                "(= (ite @guard true q) (or q @guard))",
                23,
            ),
            (
                "or_simplify",
                "(= (or @guard true) true)",
                "(= (or @guard true) false)",
                13,
            ),
            (
                "equiv_simplify",
                "(= (= @guard false) (not @guard))",
                "(= (= @guard false) (not (= x z)))",
                16,
            ),
        ] {
            let check = |conclusion, max_certificate_edges| {
                let proof = format!(
                    "(step s (cl {conclusion}) :rule {rule})
                     (assume a b) (assume n (not b))
                     (step r (cl) :rule resolution :premises (a n))",
                );
                check_unrolling(
                    query.to_vec(),
                    proof.into_bytes(),
                    CertificateCheckLimits {
                        max_certificate_edges,
                        ..CertificateCheckLimits::default()
                    },
                )
            };
            assert!(
                matches!(check(valid, exact), Ok(SmtProofCheck::Verified)),
                "{rule}"
            );
            for conclusion in [valid, wrong] {
                assert!(
                    matches!(
                        check(conclusion, exact - 1),
                        Ok(SmtProofCheck::Stopped(IncompleteCause::Stopped { stop }))
                            if stop.setting == Some(ModelCheckLimit::CertificateMaxEdges.setting())
                                && stop.bound == Some(exact - 1)
                                && stop.needed.as_ref().is_some_and(|need| need.amount == filament_exact::Needed::Exact(exact))
                    ),
                    "{rule}: {conclusion}"
                );
            }
            assert!(
                matches!(
                    check(wrong, exact),
                    Err(CertificateRejection {
                        rule: CertificateRule::ProofStepInvalid,
                        at: CertificateLocus::ProofStep {
                            part: QueryPart::Unrolling,
                            index: 0,
                        },
                    })
                ),
                "{rule}"
            );
        }
    }

    #[trace("TC-893", "FR-314-AC-21")]
    #[test]
    fn shared_aliases_charge_expanded_edges_without_expanding_the_walk() {
        use std::fmt::Write;

        let query = b"(set-logic QF_LIA) (declare-const x Int) (declare-const b Bool)
                     (assert b) (assert (not b)) (check-sat)";
        let check = |rule, depth, max_certificate_edges| {
            let mut definitions = String::from("(define-fun t0 () Int 1)\n");
            for index in 1..=depth {
                let child = index - 1;
                writeln!(
                    definitions,
                    "(define-fun t{index} () Int (+ t{child} t{child}))"
                )
                .unwrap();
            }
            let proof = format!(
                r#"{definitions}
                   (step s (cl (= b false)) :rule rare_rewrite :args ("{rule}" x t{depth}))
                   (assume a b) (assume n (not b))
                   (step r (cl) :rule resolution :premises (a n))"#,
            );
            check_unrolling(
                query.to_vec(),
                proof.into_bytes(),
                CertificateCheckLimits {
                    max_certificate_edges,
                    ..CertificateCheckLimits::default()
                },
            )
        };
        // The shared term has only 46 allocations but 2^46 - 1 expanded nodes.
        let needed = (1_u64 << 46) + 56;
        assert!(matches!(
            check("arith-leq-norm", 45, 64),
            Ok(SmtProofCheck::Stopped(IncompleteCause::Stopped { stop }))
                if stop.setting == Some(ModelCheckLimit::CertificateMaxEdges.setting())
                    && stop.bound == Some(64)
                    && stop.needed.as_ref().is_some_and(|need| need.amount == filament_exact::Needed::Exact(needed))
        ));
        assert!(matches!(
            check("arith-leq-norm", 64, u64::MAX),
            Ok(SmtProofCheck::Stopped(IncompleteCause::Stopped { stop }))
                if stop.setting == Some(ModelCheckLimit::CertificateMaxEdges.setting())
                    && stop.bound == Some(u64::MAX)
                    && stop.needed.as_ref().is_some_and(|need| need.amount == filament_exact::Needed::Unrepresentable)
        ));
        assert!(matches!(
            check("unknown-rewrite", 45, 64),
            Ok(SmtProofCheck::Unverifiable {
                part: QueryPart::Unrolling,
                step: 46,
            })
        ));
    }

    #[trace("TC-893", "FR-314-AC-21")]
    #[test]
    #[ignore = "requires the captured bounded.smt2 and bounded.alethe files in FSL_BOUNDED_CAPTURE"]
    fn captured_bounded_cvc5_refutation_checks_without_rewriting() {
        let root = std::path::PathBuf::from(std::env::var_os("FSL_BOUNDED_CAPTURE").unwrap());
        let query = std::fs::read(root.join("bounded.smt2")).unwrap();
        let proof = std::fs::read(root.join("bounded.alethe")).unwrap();
        let result = check_unrolling(query, proof, CertificateCheckLimits::default());
        assert!(matches!(result, Ok(SmtProofCheck::Verified)), "{result:?}");
    }
}
