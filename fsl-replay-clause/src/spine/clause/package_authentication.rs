// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-283, FR-522: the emission a clock-bearing trace is authenticated
//! against, built from a checked package the caller already holds.

use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::catalog::InternalFault;
use fsl_package::{
    CheckedPackage, Emission, EmitRefusal, TemporalClockSelection, UseEmissionBudget,
};
use fsl_semantics::model::intake::ModelPackageInput;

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
    /// A dependency's strict read reached its `i2.read_storage_bytes` bound.
    Limit(fsl_foundation::diagnostic::LimitExceeded),
    /// Another kernel stop of a dependency's strict read.
    Stopped(filament_exact::Stop),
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
/// `limits` is the published default [`SpineLimits`] of the emit and import
/// ceilings: FR-283's request takes no limit for them, so the caller passes
/// the default.
///
/// # Errors
///
/// [`AuthenticationFailure`] when emission refuses, is cancelled, or does not
/// read back.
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
        fsl_package::source_emission_operation(package, &mut owner)
            .and_then(|mut operation| {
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
        EmitRefusal::Cancelled { cause } => AuthenticationFailure::Cancelled(cause),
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
        _ => AuthenticationFailure::Fault(InternalFault::new(
            "FR-050",
            "emission-of-a-checked-package-with-selections",
        )),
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
    .map_err(|refusal| match refusal.stop() {
        Some(stop) => closure_stop(stop.clone()),
        None => AuthenticationFailure::PackagesDoNotAdmit(PackagesStage::Closure),
    })?;
    let admitted = match filament_contract_model::CheckedPackageV2::read(
        emission.package().bytes(),
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        &evidence,
    ) {
        filament_contract_model::CheckedPackageV2ReadResult::Admitted(admitted) => *admitted,
        _ => {
            return Err(AuthenticationFailure::PackagesDoNotAdmit(
                PackagesStage::StrictRead,
            ))
        }
    };
    Ok(PackageAuthentication { emission, admitted })
}

/// What stopped a dependency's strict read: never a defect of the documents.
fn closure_stop(stop: filament_exact::Stop) -> AuthenticationFailure {
    use fsl_foundation::{diagnostic::LimitExceeded, Setting};
    if let Some(limit) = LimitExceeded::of_storage_stop(Setting::I2ReadStorageBytes, &stop) {
        return AuthenticationFailure::Limit(limit);
    }
    match stop {
        filament_exact::Stop::Cancelled { cause } => AuthenticationFailure::Cancelled(cause),
        stop => AuthenticationFailure::Stopped(stop),
    }
}
