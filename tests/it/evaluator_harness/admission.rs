// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-402 "Admission refusals": FSL's `CaseAdmission` for the std reference.
//!
//! A case is compiled once through `fsl_replay::compile_package` (the compile
//! refusal and the `package_id`) and once through the spine's check, which
//! hands back the in-process `CheckedPackage` both evaluators run. Nothing
//! here evaluates.

use std::collections::BTreeMap;

use filament_checked::model::function::CheckedFunctions;
use filament_eval_corpus::{
    AdmissionCode, AdmissionRefusal, CaseAdmission, CaseRecord, Dependency, PackageId, Source,
    SourceLabels, SourceRef,
};
use filament_exact::{Cancel, LimitKind, NodeKey, Value, ValueLimits};
use fsl_foundation::Setting;
use fsl_replay::spine::{
    self, CheckedUnit, DependencyInput, FrontEndFailure, ParseRequest, SpineLimits,
    SuppliedLibrary,
};
use fsl_replay::WitnessValue;
use fsl_replay::{
    compile_package, CompileUnit, ReplayLimits, ReplayRefusal, SourceIdentity, StageLimits,
};
use fsl_replay_base::limits::ValueLimitsExt;
use fsl_replay_base::test_support::prelude::{
    fixture_integer_value, FixtureCheckedCopy, FixtureContext,
};

/// The manifest name every corpus unit compiles under.
const PACKAGE_NAME: &str = "evaluator-corpus";

/// A case admitted for both evaluators: the same checked package, callable and
/// completed arguments, and the same limits.
pub(crate) struct Admitted {
    unit: CheckedUnit,
    name: String,
    identity: NodeKey,
    arguments: Vec<Value>,
    limits: ValueLimits,
}

impl Admitted {
    /// The checked package both evaluators run.
    pub(crate) fn package(&self) -> &fsl_package::CheckedPackage {
        self.unit.package()
    }

    /// The called function's declared name.
    pub(crate) fn name(&self) -> &str {
        &self.name
    }

    /// The called function's minted identity.
    pub(crate) fn identity(&self) -> &NodeKey {
        &self.identity
    }

    /// The completed arguments.
    pub(crate) fn arguments(&self) -> &[Value] {
        &self.arguments
    }

    /// The case's scalar limits: FR-100's defaults, with the case's overrides.
    pub(crate) fn limits(&self) -> ValueLimits {
        self.limits
    }
}

/// The compile of one case's inputs: its `package_id`.
pub(crate) struct Compiled {
    pub(crate) package_id: PackageId,
}

/// The compile adapter keeps bounded Stops distinct until the corpus boundary.
#[derive(Debug)]
pub(crate) enum CompileFailure {
    /// The dependency list could not be admitted.
    DependencyInput(String),
    /// A source compile refused with a catalog code.
    Refused(String),
    /// A successful compile produced an unreadable artifact.
    Artifact(String),
    /// The bounded route stopped before it could produce a compile result.
    Stopped(Box<ReplayRefusal>),
}

impl From<String> for CompileFailure {
    fn from(error: String) -> Self {
        Self::Artifact(error)
    }
}

fn source_identity(source: &Source) -> SourceIdentity {
    SourceIdentity::new(
        source.identity.authority.clone(),
        source.identity.identity.clone(),
    )
}

fn dependency_input(dependencies: &[Dependency]) -> Result<DependencyInput, String> {
    DependencyInput::new(dependencies.iter().map(|dependency| SuppliedLibrary {
        identity: dependency.identity.clone(),
        source: source_identity(&dependency.source),
        path: dependency.source.path.clone(),
        bytes: dependency.source.text.clone().into_bytes(),
    }))
    .map_err(|refusal| format!("{refusal:?}"))
}

/// The compile `compile_package` makes of `source` with `dependencies`, as
/// the `package_id` it declares, or the catalog code of its refusal.
pub(crate) fn compile(
    source: &Source,
    dependencies: &[Dependency],
) -> Result<Compiled, CompileFailure> {
    let input = dependency_input(dependencies).map_err(CompileFailure::DependencyInput)?;
    let fixture = FixtureContext::new();
    let compiled = compile_package(
        fsl_replay::CompileRequest::new(
            CompileUnit {
                source: source_identity(source),
                package_name: PACKAGE_NAME.to_owned(),
                path: &source.path,
                bytes: source.text.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &input,
            StageLimits::default(),
            ReplayLimits::default(),
        ),
        &fixture.exec(),
    )
    .map_err(|refusal| match refusal {
        ReplayRefusal::Stopped(_) => CompileFailure::Stopped(Box::new(refusal)),
        refusal => CompileFailure::Refused(refusal.code().as_str().to_owned()),
    })?;
    let document: serde_json::Value = serde_json::from_slice(compiled.package().bytes())
        .map_err(|error| format!("emitted package is not JSON: {error}"))?;
    let identity = document["name"]
        .as_str()
        .ok_or_else(|| "emitted package has no identity".to_owned())?
        .to_owned();
    let version = document["contract_version"]
        .as_str()
        .ok_or_else(|| "emitted package has no contract version".to_owned())?
        .to_owned();
    let mut sources: Vec<SourceRef> = document["lock"]["sources"]
        .as_array()
        .ok_or_else(|| "emitted package has no lock.sources".to_owned())?
        .iter()
        .map(|entry| SourceRef {
            authority: entry["authority"].as_str().unwrap_or_default().to_owned(),
            identity: entry["identity"].as_str().unwrap_or_default().to_owned(),
        })
        .collect();
    sources.sort_by(|a, b| (&a.authority, &a.identity).cmp(&(&b.authority, &b.identity)));
    Ok(Compiled {
        package_id: PackageId {
            identity,
            version,
            sources,
        },
    })
}

fn check(source: &Source, dependencies: &[Dependency]) -> Result<CheckedUnit, FrontEndFailure> {
    let input = dependency_input(dependencies)
        .expect("the admitted case dependencies form a dependency input");
    let identity = source_identity(source);
    let limits = SpineLimits::default();
    let cancel = Cancel::new();
    let parsed = spine::parse(
        &ParseRequest {
            source: &identity,
            path: &source.path,
            bytes: source.text.as_bytes(),
        },
        limits.source,
        &cancel,
    )?
    .into_value();
    let fixture = fsl_replay_base::test_support::FixtureContext::new().with_cancel(cancel.clone());
    let models = spine::select(
        &parsed,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        limits.model,
        fixture.bounds(),
        fixture.storage(),
    )?
    .into_value();
    spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            PACKAGE_NAME.to_owned(),
            &models,
            &input,
            limits,
            fixture.bounds(),
            fixture.storage(),
        ),
    )
    .map(|staged| staged.into_value())
}

/// One FR-071 `WitnessValue` argument as a kernel value. Version 1 of the
/// corpus carries `Boolean` and `Integer` arguments only.
fn argument(wire: &serde_json::Value) -> Result<Option<Value>, filament_exact::Stop> {
    let Ok(bytes) = serde_json::to_vec(wire) else {
        return Ok(None);
    };
    let decoded = WitnessValue::from_wire_bytes(
        &bytes,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    );
    let decoded = match decoded {
        Ok(decoded) => decoded,
        Err(fsl_replay_base::witness::EntryReadError::Fault(_)) => return Ok(None),
        Err(fsl_replay_base::witness::EntryReadError::Stopped(stop)) => return Err(stop),
    };
    match &decoded {
        WitnessValue::Boolean(value) => Ok(Some(Value::Boolean(*value))),
        WitnessValue::Integer(value) => Ok(Some(Value::Integer(fixture_integer_value(*value)))),
        WitnessValue::ExactInteger(value) => Ok(Some(Value::Integer(value.fixture_copy()))),
        _ => Ok(None),
    }
}

/// The wire form of an `Integer` argument, produced by the witness encoder.
pub(crate) fn integer_argument(value: i128) -> serde_json::Value {
    wire(&WitnessValue::Integer(value))
}

/// The wire form of a `Boolean` argument, produced by the witness encoder.
pub(crate) fn boolean_argument(value: bool) -> serde_json::Value {
    wire(&WitnessValue::Boolean(value))
}

fn wire(value: &WitnessValue) -> serde_json::Value {
    let text = value
        .to_value_text(
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("an integer or boolean encodes");
    serde_json::from_str(&text).expect("the witness text is JSON")
}

/// The limits of a case: FR-100's defaults for every counter, with the
/// case's own entries applied.
pub(crate) fn value_limits(case: &BTreeMap<LimitKind, u64>) -> ValueLimits {
    let mut limits = fsl_replay_base::limits::default_value_limits();
    for (kind, amount) in case {
        let setting = match kind {
            LimitKind::IntegerBits => Setting::ValueIntegerBits,
            LimitKind::DecimalDigits => Setting::ValueDecimalDigits,
            LimitKind::ScaleExpansion => Setting::ValueScaleExpansion,
            LimitKind::TextInputBytes => Setting::ValueTextInputBytes,
            LimitKind::TextScalars => Setting::ValueTextScalars,
            LimitKind::NormalizedScalars => Setting::ValueNormalizedScalars,
            LimitKind::UnitEdges => Setting::ValueUnitEdges,
            LimitKind::ValueOccurrences => Setting::ValueValueOccurrences,
            // Session live occurrences are independent of scalar value limits.
            LimitKind::LiveOccurrences => continue,
        };
        let _ = limits.set_bound(setting, *amount);
    }
    limits
}

fn refusal(
    bundle: &str,
    case: &CaseRecord,
    code: AdmissionCode,
    pointer: String,
    catalog_code: Option<String>,
) -> AdmissionRefusal {
    AdmissionRefusal {
        bundle: bundle.to_owned(),
        case_id: case.case_id().to_owned(),
        code,
        pointer,
        catalog_code,
    }
}

/// FSL's std admission (FR-402 "Admission refusals").
pub(crate) struct StdAdmission;

impl CaseAdmission for StdAdmission {
    type Checked = Admitted;

    fn admit(&self, bundle: &str, case: &CaseRecord) -> Result<Admitted, AdmissionRefusal> {
        let members = case.members();
        let compiled = match compile(&members.source, &members.dependencies) {
            Ok(compiled) => compiled,
            Err(CompileFailure::Stopped(stop)) => {
                panic!("bounded compile stopped before admission: {stop:?}")
            }
            Err(
                CompileFailure::Refused(code)
                | CompileFailure::DependencyInput(code)
                | CompileFailure::Artifact(code),
            ) => {
                return Err(refusal(
                    bundle,
                    case,
                    AdmissionCode::CompileRefused,
                    "/source".to_owned(),
                    Some(code),
                ));
            }
        };
        if compiled.package_id != members.package_id {
            return Err(refusal(
                bundle,
                case,
                AdmissionCode::PackageMismatch,
                "/package_id".to_owned(),
                None,
            ));
        }
        let unit = check(&members.source, &members.dependencies).unwrap_or_else(|failure| {
            panic!("bounded spine admission did not complete: {failure:?}")
        });
        let functions: &CheckedFunctions = unit.package().checked().functions();
        let identity = functions
            .callable(&members.function)
            .map(|callable| callable.identity().clone())
            .ok_or_else(|| {
                refusal(
                    bundle,
                    case,
                    AdmissionCode::UnknownFunction,
                    "/function".to_owned(),
                    None,
                )
            })?;
        for (index, name) in members.generated_bodies.iter().enumerate() {
            if functions.function_identity(name).is_none() {
                return Err(refusal(
                    bundle,
                    case,
                    AdmissionCode::UnknownGeneratedBody,
                    format!("/generated_bodies/{index}"),
                    None,
                ));
            }
        }
        let mut arguments = Vec::with_capacity(members.arguments.len());
        for (index, wire) in members.arguments.iter().enumerate() {
            let value = argument(wire).unwrap_or_else(|stop| std::panic::panic_any(stop));
            arguments.push(value.ok_or_else(|| {
                refusal(
                    bundle,
                    case,
                    AdmissionCode::MalformedArgument,
                    format!("/arguments/{index}"),
                    None,
                )
            })?);
        }
        Ok(Admitted {
            unit,
            name: members.function.clone(),
            identity,
            arguments,
            limits: value_limits(&members.limits),
        })
    }
}

/// A source object with FSL's FR-001 labels written as the corpus writes them.
pub(crate) fn source(authority: &str, identity: &str, path: &str, text: &str) -> Source {
    Source {
        identity: SourceLabels {
            authority: authority.to_owned(),
            identity: identity.to_owned(),
            revision_namespace: "none".to_owned(),
            revision: "0".to_owned(),
        },
        path: path.to_owned(),
        text: text.to_owned(),
    }
}
