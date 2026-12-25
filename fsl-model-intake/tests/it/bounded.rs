// SPDX-License-Identifier: AGPL-3.0-or-later
//! The intake entries under the limits of [`crate::kernel`], which no fixture
//! reaches. A stop is a broken fixture, so each wrapper panics on it and
//! returns the refusals the tests read.

use filament_exact::Stop;
use fsl_forms::cst::{CompleteDiagnostic, FormsSource};
use fsl_foundation::{Diagnostic, IntakeLimits, Source};
use fsl_model_intake::{
    CompileFailure, CompiledModelUnit, ModelPackageDocument, ModelPackageInput, ReadFailure,
};
use fsl_semantics::check::{PackageDeclarations, PendingLinks, SemanticCheckRefusal};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::DomainPackageRecord;
use fsl_semantics::model::normalize::{ModelRefusal, Refusals};

use crate::kernel::{bounds, built, storage};

fn stopped(stop: &Stop) -> ! {
    panic!("the roomy test limits stop nothing: {stop:?}")
}

fn refusals_of<T, R>(result: Result<T, ReadFailure<R>>) -> Result<T, R> {
    result.map_err(|failure| match failure {
        ReadFailure::Refused(refusal) => refusal,
        ReadFailure::Stopped(stop) => stopped(&stop),
    })
}

fn diagnostics_of<T, D>(result: Result<T, CompileFailure<D>>) -> Result<T, Vec<D>> {
    result.map_err(|failure| match failure {
        CompileFailure::Diagnostics(diagnostics) => diagnostics,
        CompileFailure::Stopped(stop) => stopped(&stop),
    })
}

pub(crate) fn package_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> Result<ModelPackageInput, ModelRefusal> {
    refusals_of(fsl_model_intake::package_input(
        documents,
        &bounds(),
        &storage(),
    ))
}

pub(crate) fn package_input_from_sources<'a>(
    sources: impl IntoIterator<Item = (&'a str, &'a Source)>,
) -> Result<ModelPackageInput, ModelRefusal> {
    refusals_of(fsl_model_intake::package_input_from_sources(
        sources,
        &bounds(),
        &storage(),
    ))
}

pub(crate) fn parse_document(
    bytes: &[u8],
    limits: IntakeLimits,
) -> Result<ModelPackageDocument, ModelRefusal> {
    refusals_of(fsl_model_intake::parse_document(
        bytes,
        limits,
        &bounds(),
        &storage(),
    ))
}

pub(crate) fn parse_document_with_causes(
    bytes: &[u8],
    limits: IntakeLimits,
) -> Result<ModelPackageDocument, Refusals> {
    refusals_of(fsl_model_intake::parse_document_with_causes(
        bytes,
        limits,
        &bounds(),
        &storage(),
    ))
}

pub(crate) fn compile_model_unit(
    parsed: &FormsSource,
    limits: ModelNormalizationLimits,
) -> Result<CompiledModelUnit, Vec<Diagnostic>> {
    diagnostics_of(fsl_model_intake::compile_model_unit(
        parsed,
        limits,
        &bounds(),
        &storage(),
    ))
}

pub(crate) fn compile_model_unit_with_causes(
    parsed: &FormsSource,
    limits: ModelNormalizationLimits,
) -> Result<CompiledModelUnit, Vec<CompleteDiagnostic>> {
    diagnostics_of(fsl_model_intake::compile_model_unit_with_causes(
        parsed,
        limits,
        &bounds(),
        &storage(),
    ))
}

pub(crate) fn read_records(
    identity: &str,
    document: &ModelPackageDocument,
) -> Result<Vec<DomainPackageRecord>, Vec<ModelRefusal>> {
    built(fsl_semantics::model::intake::read_records(
        identity,
        document,
        &bounds(),
        &storage(),
    ))
}

pub(crate) fn link_dispatch(
    declarations: &mut PackageDeclarations,
    limits: ModelNormalizationLimits,
) -> Result<PendingLinks, Vec<SemanticCheckRefusal>> {
    declarations.link_dispatch(limits, &bounds(), &storage())
}
