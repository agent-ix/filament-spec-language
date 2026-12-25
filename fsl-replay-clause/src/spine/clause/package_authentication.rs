// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-283, FR-522: the emission a clock-bearing trace is authenticated
//! against, built from a checked package the caller already holds.

use filament_exact::{Cancel, CancelCause, Stop};
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::diagnostic::{LimitExceeded, StageFailure};
use fsl_package::{
    CheckedPackage, Emission, EmitRefusal, ImportViewRefusal, PackageAdmissionReaderFailure,
    PackageAdmissionRefusal, TemporalClockSelection, UseEmissionBudget,
};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;

use super::temporal::TemporalAuthentication;
use fsl_replay_spine::spine::SpineLimits;

/// A checked package emitted with the caller's clock selections and strictly
/// read back: the `temporal_bindings` rows and the admitted package a
/// `Progressed` or `Timestamped` trace's binding is compared with.
pub struct PackageAuthentication {
    emission: std::sync::Arc<Emission>,
    admitted: filament_contract_model::CheckedPackageV2,
}

impl PackageAuthentication {
    /// What [`run_package_temporal`](super::run_package_temporal) and
    /// [`authenticate_package_trace`](super::authenticate_package_trace)
    /// authenticate a trace against.
    pub fn temporal(&self) -> TemporalAuthentication<'_> {
        TemporalAuthentication {
            clock_rows: self.emission.temporal_binding_rows(),
            admitted_package: &self.admitted,
        }
    }
}

/// Why no [`PackageAuthentication`] was built.
#[derive(Debug)]
pub enum AuthenticationFailure {
    /// The caller's handle stopped the emitter or a dependency's read.
    Cancelled(CancelCause),
    /// Emission refused for want of the `TemporalClockSelection` of a
    /// clock-bearing temporal declaration.
    MissingSelection {
        /// The name of the temporal clause whose declaration has no
        /// selection; `None` for a temporal declaration that is not a
        /// clause of the package's graph, such as a `compensate` node.
        clause: Option<String>,
    },
    /// The caller's selections do not fit the checked package: a selection
    /// for no declaration, a repeated selection, a configuration of another
    /// profile or an invalid clock value.
    SelectionsDoNotFit,
    /// The caller's domain package documents do not admit the emitted
    /// package: the dependency closure does not read back, or the
    /// strict read refuses.
    PackagesDoNotAdmit(PackagesStage),
    /// Emission or read-back reached an `emit.*` or `i2.*` ceiling: the
    /// setting, its bound and the attempted count.
    Limit(LimitExceeded),
    /// A kernel stop with no setting (a value bound or a physical stop):
    /// no judgement of the package.
    Stopped(Stop),
    /// An internal failure: emission refused for a reason no caller input
    /// causes.
    Fault(InternalFault),
}

/// Where the caller's domain package documents stopped the authentication.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PackagesStage {
    /// The dependency closure does not read back under the documents.
    Closure,
    /// The strict read of the emitted package refuses under the documents.
    StrictRead,
}

/// Emit `package` with `selections` (`emit`)
/// and read the bytes back strictly, under `domain_packages` and the
/// dependency closure, as the clause run of a source does.
///
/// `limits` carries the caller's `emit.*` and `i2.*` ceilings (FR-255); a
/// ceiling reached is [`AuthenticationFailure::Limit`] naming its setting.
///
/// # Errors
///
/// [`AuthenticationFailure`] when emission refuses, is cancelled, reaches a
/// ceiling, or does not read back.
#[implements("FR-283-AC-20")]
pub fn authenticate_emission(
    package: &CheckedPackage,
    selections: &[TemporalClockSelection],
    domain_packages: &ModelPackageInput,
    limits: &SpineLimits,
    cancel: &Cancel,
) -> Result<PackageAuthentication, AuthenticationFailure> {
    let emit = limits.package.emit();
    // A package linked from a prepared source owner emits through an explicit
    // independent operation: raw emission refuses `SourceUseOwnerRequired`.
    let emitted = if fsl_package::has_original_source_operation(package) {
        let mut owner = UseEmissionBudget::new(emit, cancel);
        fsl_package::source_emission_operation(package, &mut owner).and_then(|mut operation| {
            operation.emit(&fsl_package::EmitRequest {
                temporal_selections: Some(selections),
                cancel: Some(cancel),
                ..fsl_package::EmitRequest::new(emit)
            })
        })
    } else {
        fsl_package::emit(
            package,
            &fsl_package::EmitRequest {
                temporal_selections: Some(selections),
                cancel: Some(cancel),
                ..fsl_package::EmitRequest::new(emit)
            },
        )
    };
    let emission = emitted.map_err(|refusal| match refusal {
        refusal @ (EmitRefusal::Cancelled { .. }
        | EmitRefusal::OutputLimit(_)
        | EmitRefusal::UseLocationLimit { .. }
        | EmitRefusal::Stopped(_)) => emission_stop(&refusal).unwrap_or_else(emission_fault),
        EmitRefusal::MissingTemporalClockSelection {
            source_ref, span, ..
        } => AuthenticationFailure::MissingSelection {
            clause: package
                .checked()
                .temporal_clauses()
                .iter()
                .find(|node| {
                    package
                        .checker_record()
                        .temporal_clause_facts_of(node)
                        .is_some_and(|facts| facts.span() == span)
                        && super::temporal::clause_source_ref(package, node).as_ref()
                            == Some(&source_ref)
                })
                .map(|node| node.clause().name().to_owned()),
        },
        EmitRefusal::SurplusTemporalClockSelection { .. }
        | EmitRefusal::DuplicateTemporalClockSelection { .. }
        | EmitRefusal::TemporalClockProfileMismatch { .. }
        | EmitRefusal::InvalidTemporalClockValue { .. } => {
            AuthenticationFailure::SelectionsDoNotFit
        }
        _ => emission_fault(),
    })?;
    let mut evidence = emission.evidence().clone();
    for (identity, document) in domain_packages.iter() {
        evidence
            .insert_domain_package_document(identity.as_str(), document.to_json_bytes())
            // Never happens: the emission evidence holds no domain package
            // document and `ModelPackageInput` keeps one document per identity.
            .map_err(|_| {
                AuthenticationFailure::Fault(InternalFault::new(
                    "FR-050",
                    "domain-package-documents-do-not-conflict-in-fresh-evidence",
                ))
            })?;
    }
    fsl_package::supply_closure(
        package,
        domain_packages,
        limits.imports,
        limits.package.emit(),
        &mut evidence,
        cancel,
    )
    .map_err(closure_failure)?;
    let (bounds, storage) = limits.imports.read_resources(cancel);
    let admitted = fsl_package::admit_checked_package_with_evidence_bounded(
        emission.package().bytes(),
        &evidence,
        limits.imports,
        &bounds,
        &storage,
    )
    .map_err(read_back_failure)?;
    Ok(PackageAuthentication { emission, admitted })
}

/// What stopped a strict read under its own `i2.read_storage_bytes` owner: never
/// a defect of the documents.
fn closure_stop(stop: Stop) -> AuthenticationFailure {
    if let Some(limit) =
        LimitExceeded::of_storage_stop(fsl_foundation::Setting::I2ReadStorageBytes, &stop)
    {
        return AuthenticationFailure::Limit(limit);
    }
    match stop {
        Stop::Cancelled { cause } => AuthenticationFailure::Cancelled(cause),
        stop => AuthenticationFailure::Stopped(stop),
    }
}

/// The failure a refused emission is when the caller's ceiling or handle
/// stopped it; `None` for every other refusal.
fn emission_stop(refusal: &EmitRefusal) -> Option<AuthenticationFailure> {
    match refusal {
        EmitRefusal::Cancelled { cause } => Some(AuthenticationFailure::Cancelled(*cause)),
        EmitRefusal::OutputLimit(limit) | EmitRefusal::UseLocationLimit { limit, .. } => {
            Some(AuthenticationFailure::Limit(limit.clone()))
        }
        EmitRefusal::Stopped(stop) => Some(AuthenticationFailure::Stopped((**stop).clone())),
        _ => None,
    }
}

fn emission_fault() -> AuthenticationFailure {
    AuthenticationFailure::Fault(InternalFault::new(
        "FR-050",
        "emission-of-a-checked-package-with-selections",
    ))
}

/// FR-283: a dependency closure that reaches a ceiling says which; any other
/// closure failure is the documents'.
fn closure_failure(refusal: ImportViewRefusal) -> AuthenticationFailure {
    let documents = || AuthenticationFailure::PackagesDoNotAdmit(PackagesStage::Closure);
    match refusal {
        ImportViewRefusal::Read { refusal, .. } => match *refusal {
            StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, _) => {
                AuthenticationFailure::Limit(limit)
            }
            StageFailure::Stopped(stop) => closure_stop(stop),
            StageFailure::Cancelled(cause) => AuthenticationFailure::Cancelled(cause),
            StageFailure::Fault(fault) => AuthenticationFailure::Fault(fault),
            StageFailure::Refused(_) | StageFailure::RefusedWithPayload(..) => documents(),
        },
        ImportViewRefusal::RootEmission { refusal }
        | ImportViewRefusal::Emission {
            refusal: Some(refusal),
            ..
        } => emission_stop(&refusal).unwrap_or_else(documents),
        _ => documents(),
    }
}

/// FR-283: the strict read-back's ceiling or stop, or its refusal of the
/// package under the documents.
fn read_back_failure(refusal: PackageAdmissionRefusal) -> AuthenticationFailure {
    if let Some(limit) = refusal.limit {
        return AuthenticationFailure::Limit(*limit);
    }
    match refusal.reader_failure.as_deref() {
        Some(PackageAdmissionReaderFailure::Stopped(stop)) => closure_stop(stop.clone()),
        _ => AuthenticationFailure::PackagesDoNotAdmit(PackagesStage::StrictRead),
    }
}
