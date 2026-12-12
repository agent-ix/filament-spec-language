// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the real checker against a launcher which returns unrelated E4 output.

use std::collections::BTreeMap;
use std::process::ExitCode;

use filament_exact::Cancel;
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::{SourceIdentity, Span};
use fsl_package::ClockConfiguration;
use fsl_package::UseEmissionBudget;
use fsl_package::{AdmittedPackages, ImportViewRefusal};
use fsl_package_base::internal::source::{ProtocolProvision, SourceWriter};
use fsl_package_base::{
    CheckedPackage, Emission, EmitLimits, EmitRefusal, Import, LinkRefusal, TemporalClockSelection,
};
use fsl_semantics::check::{
    SourceCheckedGraph, SourcePreparation, SourcePreparedCheckRefusal, SourceUseRefusal,
};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::trace;

use super::certificate_kinds::{domain, package_request, package_source};
use fsl_probability_check::{Command, Compiler};
use fsl_replay::probability_compilation::ProbabilityWork;
use serde_json::{json, Value};

struct OtherEmission(UseEmissionBudget);

struct Substitute;

impl Compiler for Substitute {
    type Writer = OtherEmission;

    fn compile(work: ProbabilityWork<'_, '_>) {
        work.compile::<Self::Writer>();
    }
}

impl SourceWriter for OtherEmission {
    type Admitted = AdmittedPackages;
    type ClosureError = ImportViewRefusal;

    fn begin(limits: EmitLimits, cancel: &Cancel) -> Self {
        Self(UseEmissionBudget::new(limits, cancel))
    }

    fn prepare(
        &mut self,
        request: SourcePreparation<'_>,
    ) -> Result<(), SourcePreparedCheckRefusal<EmitRefusal>> {
        self.0.prepare(request)
    }

    fn source_refusal(refusal: SourceUseRefusal<EmitRefusal>) -> EmitRefusal {
        UseEmissionBudget::source_refusal(refusal)
    }

    fn link(
        self,
        graph: SourceCheckedGraph,
        imports: Vec<Import>,
        limits: EmitLimits,
    ) -> Result<CheckedPackage, LinkRefusal> {
        self.0.link(graph, imports, limits)
    }

    fn selection(
        source: RawSourceRef,
        span: Span,
        clock: ClockConfiguration,
    ) -> TemporalClockSelection {
        UseEmissionBudget::selection(source, span, clock)
    }

    fn dependency(
        package: &CheckedPackage,
        selections: &[TemporalClockSelection],
        limits: EmitLimits,
        cancel: &Cancel,
    ) -> Result<Emission, EmitRefusal> {
        UseEmissionBudget::dependency(package, selections, limits, cancel)
    }

    fn protocols<'a>(
        &'a mut self,
        package: &'a CheckedPackage,
        selections: &[TemporalClockSelection],
        limits: EmitLimits,
        cancel: &Cancel,
        encoding: fsl_package_base::internal::source::SourceEncoding,
    ) -> Result<ProtocolProvision<'a>, EmitRefusal> {
        let mut result = self
            .0
            .protocols(package, selections, limits, cancel, encoding)?;
        let (original, _) =
            super::bounded::compile_source_with(&package_source(), domain().as_bytes());
        let other = fsl_replay::spine::package(
            &original,
            fsl_replay::spine::PackageEmissionLimits::default(),
            cancel,
        )
        .expect("the original source emits")
        .into_value();
        assert_ne!(
            result.emission.as_ref().unwrap().package().bytes(),
            other.package().bytes()
        );
        result.emission = Some(other.emission().clone());
        Ok(result)
    }

    fn dependencies(
        package: &CheckedPackage,
        limits: EmitLimits,
        admitted: Option<&Self::Admitted>,
    ) -> Result<BTreeMap<LibraryName, Emission>, Self::ClosureError> {
        UseEmissionBudget::dependencies(package, limits, admitted)
    }
}

#[test]
#[trace("TC-2065", "FR-282-AC-20")]
fn replacing_only_the_recompiled_emission_preserves_the_package_mismatch() {
    let mut request = package_request(&package_source());
    let other = package_source().replace(
        "terminal Stop",
        "reward extra on Msg::send_a = 1;\nterminal Stop",
    );
    request["byte_provision"][0][2] = json!(other.as_bytes());
    let input = serde_json::to_vec(&request).unwrap();
    let mut bytes = Vec::new();
    let command = Command(Substitute);
    let code = command.execute(std::iter::empty(), input.as_slice(), &mut bytes);
    let output: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(code, ExitCode::from(2), "{output}");
    assert_eq!(output["status"], "refused");
    assert_eq!(
        output["reason"],
        "conflicting_identity: probability certificate package"
    );
}
