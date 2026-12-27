// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-182 (ADR-023 HC-6, HC-7) and FR-315 "Product identity": the request
//! and identity of an HP-2 product, and what an EN-2 unrolling or EN-3
//! k-induction run over an HP-2 item returns, which
//! `settle_hyper_smt` settles.
//!
//! CG runs FR-315's base and step queries and constructs a
//! [`HyperSmtOutcome`] from the pair of answers. The identity it carries is
//! the one `encode_hyper_query` returned with the queries, so the settlement
//! can refuse an outcome that answers another item.

use std::collections::BTreeSet;

use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::hyper::HyperForm;
use filament_exact::{Bounds, CancelCause};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::smt::{Refusal, SmtEncodingLimits, SmtEncodingRefusal};
use ix_trace_rs::implements;

use crate::model_check::hyper_counterexample::HyperCounterexample;
use crate::model_check::subject_identity::SubjectIdentity;
use fsl_foundation::stop_record::StopRecord;

/// FR-315's request for one instance of an HP-2 clause.
///
/// The request has these five members and no other: the clause and the
/// subjects carry the checked nodes the encoder reads, so it needs no
/// evaluator seam.
#[derive(Clone, Copy)]
pub struct HyperQueryRequest<'a> {
    /// The checked hyper clause (FR-172).
    pub clause: &'a CheckedHyperClause,
    /// One subject per alias, in `clause.aliases()` order.
    pub subjects: &'a [ModelSubject<'a>],
    /// One `(parameter, key)` pair per object parameter, in parameter order
    /// (FR-183's binding).
    pub instance: &'a [(String, String)],
    /// The value bounds and cancellation for evaluating `μ_U` while the query
    /// is encoded.
    pub bounds: &'a Bounds,
    /// The request's encoding limits.
    pub encoding: SmtEncodingLimits,
}

/// The product member whose checked binding differs from an SMT candidate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProductMember {
    /// The clause occurrence.
    Clause,
    /// The ordered subject identities.
    Subjects,
    /// The exact object-parameter instance.
    Instance,
}

impl std::fmt::Display for ProductMember {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Clause => "clause",
            Self::Subjects => "subjects",
            Self::Instance => "instance",
        })
    }
}

/// FSL's identity of the HP-2 product and instance a hyper query encodes.
///
/// It is made of existing canonical identities only, has no digest of its
/// own and no wire form, and only [`HyperProductIdentity::of`] and
/// `encode_hyper_query` make one: a caller cannot write one as a struct
/// literal, serialize one or deserialize one (FR-315-AC-14).
#[derive(Debug, Eq, Hash, PartialEq)]
pub struct HyperProductIdentity {
    clause: OccurrenceKey,
    subjects: Vec<SubjectIdentity>,
    instance: Vec<(String, String)>,
}

impl HyperProductIdentity {
    /// The identity of the product and instance `request` names. It
    /// evaluates no `μ_U` conjunct and charges nothing to the request's
    /// meter.
    ///
    /// # Errors
    ///
    /// [`SmtEncodingRefusal`] on the first of `hyper-form`,
    /// `subject-binding`, `instance-binding` and `product-identity` that
    /// applies, in that order.
    pub fn of(
        request: &HyperQueryRequest<'_>,
        ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<Self, SmtEncodingRefusal> {
        let clause = request.clause;
        if !matches!(clause.form(), Some(HyperForm::Universal)) {
            return Err(Refusal::HyperForm {
                clause: clause.name().to_owned(),
                form: form_name(clause.form()),
            }
            .into());
        }
        check_subjects(clause, request.subjects)?;
        check_instance(clause, request.subjects, request.instance, ctx)?;
        let package = request.subjects[0]
            .simulation
            .source_package()
            .ok_or(SmtEncodingRefusal::fault("hyper-query-reads-source-forms"))?;
        let no_identity = || Refusal::ProductIdentity {
            clause: clause.name().to_owned(),
        };
        let occurrence = clause.occurrence().ok_or_else(no_identity)?;
        let subjects = request
            .subjects
            .iter()
            .map(|subject| SubjectIdentity::of(subject, ctx.bounds(), ctx.builder()))
            .collect::<Result<Vec<_>, _>>()?;
        if !package
            .checked()
            .hyper_clauses()
            .iter()
            .any(|declared| declared.occurrence() == Some(occurrence))
        {
            return Err(no_identity().into());
        }
        Ok(Self {
            clause: occurrence.clone(),
            subjects,
            instance: request.instance.to_vec(),
        })
    }

    /// The clause's `hyperproperty` claim occurrence in the checked-package
    /// v2 emission.
    pub const fn clause(&self) -> &OccurrenceKey {
        &self.clause
    }

    /// FR-336's projection of each subject, in `clause.aliases()` order.
    pub fn subjects(&self) -> &[SubjectIdentity] {
        &self.subjects
    }

    /// The request's instance, in parameter order.
    pub fn instance(&self) -> &[(String, String)] {
        &self.instance
    }
}

/// The form a clause has, as `hyper-form` names it.
const fn form_name(form: Option<HyperForm>) -> &'static str {
    match form {
        None => "a clause under a profile other than infinite-trace",
        Some(HyperForm::StepRelation) => "HP-1",
        Some(HyperForm::Universal) => "HP-2",
        Some(HyperForm::ForallExistsSafety) => "HP-3",
        Some(HyperForm::Other { .. }) => "HP-4",
        Some(HyperForm::SingleExistential) => "HP-5",
        Some(HyperForm::ProjectionAligned) => "HP-6",
    }
}

/// `subject-binding`: one subject per alias, all over the first subject's
/// checked package. The checked graph keeps no alias-to-model map, so the
/// model of an alias is read as the package it is declared in.
fn check_subjects(
    clause: &CheckedHyperClause,
    subjects: &[ModelSubject<'_>],
) -> Result<(), SmtEncodingRefusal> {
    let aliases = clause.identity().aliases();
    let binding = |alias: Option<&str>| Refusal::SubjectBinding {
        alias: alias.map(str::to_owned),
    };
    let Some(first) = subjects.first() else {
        return Err(binding(aliases.first().map(|alias| alias.as_str())).into());
    };
    for (index, alias) in aliases.iter().enumerate() {
        let Some(subject) = subjects.get(index) else {
            return Err(binding(Some(alias.as_str())).into());
        };
        let (one, other) = (
            first.simulation.input.evaluator,
            subject.simulation.input.evaluator,
        );
        if !std::ptr::addr_eq(one, other) {
            return Err(binding(Some(alias.as_str())).into());
        }
    }
    if subjects.len() > aliases.len() {
        return Err(binding(None).into());
    }
    Ok(())
}

/// `instance-binding`: one pair per parameter, in parameter order, each key an
/// instance of that parameter (FR-125 "Instancing"). A subject whose initial
/// list is empty accepts every key of the overlapping populations' universes,
/// since the item settles `NoInitialState`. A subject that FR-120 does not
/// admit lists no populations, so its key is read against the keys of all of
/// the subject's universes, and its admission is refused by
/// `encode_hyper_query` after the identity checks. A subject that admits and
/// whose instances cannot be listed refuses `instance-binding`.
///
/// # Errors
///
/// A refusal as above; a fault when a parameter names an alias that is not
/// an alias of the clause.
#[implements("FR-315-AC-59")]
fn check_instance(
    clause: &CheckedHyperClause,
    subjects: &[ModelSubject<'_>],
    instance: &[(String, String)],
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<(), SmtEncodingRefusal> {
    let binding = |parameter: &str| Refusal::InstanceBinding {
        parameter: parameter.to_owned(),
    };
    for (index, parameter) in clause.parameters().iter().enumerate() {
        let slot = clause
            .identity()
            .aliases()
            .iter()
            .position(|alias| *alias == parameter.alias())
            .ok_or_else(|| SmtEncodingRefusal::fault("a parameter names an alias of the clause"))?;
        let Some(subject) = subjects.get(slot) else {
            return Err(binding(parameter.name()).into());
        };
        let Some((name, key)) = instance.get(index) else {
            return Err(binding(parameter.name()).into());
        };
        if *name != parameter.name() {
            return Err(binding(parameter.name()).into());
        }
        let listed = match ModelSystem::new(subject.simulation.clone(), ctx) {
            Ok(system) => {
                match system.hyper_bindable(parameter.object(), ctx.bounds(), ctx.builder()) {
                    Ok(listed) => listed,
                    Err(fsl_eval::simulation::NotSimulated::Stopped(stop)) => {
                        return Err(stop.into())
                    }
                    Err(_) => return Err(binding(parameter.name()).into()),
                }
                .into_iter()
                .map(|instance| instance.key)
                .collect::<BTreeSet<_>>()
            }
            Err(fsl_semantics::model::observation::AdmissionFailure::Stopped(stop)) => {
                return Err(stop.into())
            }
            Err(fsl_semantics::model::observation::AdmissionFailure::Recorded(record)) => {
                return Err(record.into())
            }
            Err(_) => subject
                .simulation
                .universes
                .iter()
                .flat_map(|universe| universe.keys.iter().cloned())
                .collect(),
        };
        if !listed.contains(key) {
            return Err(binding(parameter.name()).into());
        }
    }
    if instance.len() > clause.parameters().len() {
        return Err(binding(&instance[clause.parameters().len()].0).into());
    }
    Ok(())
}

/// The result of one EN-2 or EN-3 SMT run over an HP-2 item.
#[derive(Debug, Eq, PartialEq)]
pub enum HyperSmtResult {
    /// The base and the step query were both unsatisfiable at `depth`.
    Inductive {
        /// The induction depth `k`.
        depth: u64,
    },
    /// The base query was unsatisfiable and the step query satisfiable at
    /// `depth`: the induction is not closed.
    InductionNotClosed {
        /// The induction depth `k`.
        depth: u64,
    },
    /// The solver found a counterexample for FSL to replay itself (FR-183).
    Violated {
        /// The counterexample evidence.
        counterexample: Box<HyperCounterexample>,
        /// The query that produced it.
        method: SmtMethod,
    },
    /// EN-2 reached its requested bound without a replayable lasso.
    BoundReached {
        /// The last depth searched.
        depth: u64,
    },
    /// The solver did not decide a query, or stopped for an unnamed resource.
    Unknown {
        /// The depth at which the solver did not decide.
        depth: u64,
        /// The query that was undecided.
        method: SmtMethod,
    },
    /// The backend's own wall clock expired.
    TimedOut {
        /// The query whose backend wall clock expired.
        method: SmtMethod,
    },
    /// A request limit stopped a query.
    LimitStopped {
        /// The request limit that stopped the query.
        limit: StopRecord,
        /// The query that stopped.
        method: SmtMethod,
    },
    /// The solver crashed or returned an unparseable response.
    BackendFault {
        /// The query whose backend failed.
        method: SmtMethod,
    },
    /// The run's cancellation handle tripped.
    Cancelled {
        /// The cancellation handle's cause.
        source: CancelCause,
        /// The query that was cancelled.
        method: SmtMethod,
    },
    /// Encoding the EN-3 query refused.
    EncodingRefused {
        /// The reason the EN-3 query could not be encoded.
        refusal: SmtEncodingRefusal,
    },
}

/// The SMT query family that produced a result.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SmtMethod {
    /// An EN-3 base or step query.
    KInduction,
    /// An EN-2 bounded-unrolling query.
    SmtUnrolling,
}

impl SmtMethod {
    /// The terminal-record spelling of this method.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::KInduction => "k-induction",
            Self::SmtUnrolling => "smt-unrolling",
        }
    }
}

/// An SMT run's result with the identity of the product and instance its
/// queries encoded.
#[derive(Debug, Eq, PartialEq)]
pub struct HyperSmtOutcome {
    /// What the run found.
    pub result: HyperSmtResult,
    /// The `product` of the queries the result answers; `Err` only when
    /// FR-315's `of` faulted (FR-315 "Outcome handoff").
    pub product: Result<HyperProductIdentity, InternalFault>,
}
