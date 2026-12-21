// SPDX-License-Identifier: AGPL-3.0-or-later
#![allow(
    dead_code,
    reason = "each test crate that declares this module uses only part of it"
)]
//! The shared checked-package fixture of `fsl-analyze`'s test files and of
//! the other test crates that include them (NFR-144): the one [`World`], the
//! one S1-to-assemble pipeline of a test unit and the one state-snapshot
//! writer.
//!
//! A crate root declares it once, as `mod shared_world`. `fsl-replay`'s unit
//! tests compile it, so it names no `fsl_analyze` item. It only builds inputs:
//! it holds no certificate, key, expected verdict or checker entry.

use std::collections::BTreeMap;
use std::sync::Arc;

use super::CheckedPackage;
use filament_exact::Stop;
use fsl_replay_base::test_support::prelude::FixtureContext;
use fsl_semantics::check::{AdmittedImport, PackageDeclarations};
use fsl_semantics::model::intake::{ModelPackageInput, UnitIntakeCause};
use fsl_semantics::model::observation::{DocumentProvision, DocumentRef};
use serde_json::{json, Value as Json};

pub(crate) fn package_input_or_panic<T, E: std::fmt::Debug>(
    result: Result<T, fsl_model_intake::ReadFailure<E>>,
) -> T {
    match result {
        Ok(input) => input,
        Err(fsl_model_intake::ReadFailure::Refused(refusal)) => {
            panic!("the test package input admits: {refusal:?}")
        }
        Err(fsl_model_intake::ReadFailure::Stopped(stop)) => std::panic::panic_any(stop),
    }
}

/// A checked package, the documents it is read with and its initial states. A
/// test file with more to hold names its own `extra`.
pub(crate) struct World<E> {
    pub(crate) package: Arc<CheckedPackage>,
    pub(crate) documents: ModelDocuments,
    pub(crate) initial: Vec<DocumentRef>,
    pub(crate) extra: E,
}

/// The documents of a subject: its domain package input and its snapshots.
pub(crate) struct ModelDocuments {
    /// The first domain package document; empty where the unit selects no
    /// model.
    pub(crate) document: Vec<u8>,
    pub(crate) packages: ModelPackageInput,
    pub(crate) snapshots: DocumentProvision,
}

impl ModelDocuments {
    /// The domain package `document`, with no snapshot yet.
    pub(crate) fn new(document: Vec<u8>) -> Self {
        let context = FixtureContext::new();
        Self {
            packages: package_input_or_panic(fsl_model_intake::package_input(
                [document.as_slice()],
                context.bounds(),
                context.storage(),
            )),
            document,
            snapshots: BTreeMap::new(),
        }
    }

    /// The input of a unit that selects no model.
    pub(crate) fn without_models() -> Self {
        let context = FixtureContext::new();
        Self {
            document: Vec::new(),
            packages: package_input_or_panic(fsl_model_intake::package_input(
                std::iter::empty::<&[u8]>(),
                context.bounds(),
                context.storage(),
            )),
            snapshots: BTreeMap::new(),
        }
    }

    /// [`write_snapshot`] into these documents.
    pub(crate) fn write(&mut self, name: &str, model: &str, populations: Vec<Json>) -> DocumentRef {
        write_snapshot(&mut self.snapshots, name, model, populations)
    }

    /// The bytes of each provisioned snapshot, by label.
    pub(crate) fn snapshot_bytes(&self) -> impl Iterator<Item = (&DocumentRef, &Vec<u8>)> {
        self.snapshots.iter()
    }
}

/// Provisions in `snapshots` the initialization snapshot `name` of the model
/// package `model` holding `populations`, and returns its label.
pub(crate) fn write_snapshot(
    snapshots: &mut DocumentProvision,
    name: &str,
    model: &str,
    populations: Vec<Json>,
) -> DocumentRef {
    let bytes = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": name},
        "observation": "current", "model": {"identity": model},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": populations,
    })
    .to_string()
    .into_bytes();
    snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    DocumentRef {
        authority: "test".to_owned(),
        identity: name.to_owned(),
    }
}

/// The source identity and path a unit is parsed under.
pub(crate) struct UnitSource<'a> {
    pub(crate) authority: &'a str,
    pub(crate) identity: &'a str,
    pub(crate) path: &'a str,
}

/// Whether the pipeline parses the selected models' operation clauses.
#[derive(Clone, Copy)]
pub(crate) enum OperationClauses {
    Parsed,
    Unparsed,
}

/// The stage a unit stopped at, with that stage's refusal as text.
#[derive(Debug)]
pub(crate) enum UnitFailure {
    Read(String),
    Syntax(String),
    Forms(String),
    Admission(String),
    Stopped(Stop),
    OperationClauses(String),
    Assembly(String),
}

/// S1 and S2 of `text`.
pub(crate) fn parse_unit(
    context: &fsl_cst::ParserContext,
    text: &str,
    source: &UnitSource<'_>,
) -> Result<(fsl_cst::ParsedSource, fsl_forms::ParsedUnit), UnitFailure> {
    let parsed = fsl_cst::parse(
        context,
        fsl_foundation::SourceIdentity::new(source.authority, source.identity),
        source.path,
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .map_err(|refusal| UnitFailure::Read(format!("{refusal:?}")))?;
    if !parsed.is_admissible() {
        return Err(UnitFailure::Syntax(format!(
            "{text}: {:?}",
            parsed.diagnostics()
        )));
    }
    let built = fsl_forms::build_unit(&parsed)
        .map_err(|refusal| UnitFailure::Forms(format!("{refusal:?}")))?;
    Ok((parsed, built))
}

/// S1 to assembly of `text` over `packages` as the checked package
/// `package_name`: parse, build, admit the model selections and assemble with
/// `imports`. A caller edits the declarations and checks them.
pub(crate) fn declarations(
    text: &str,
    source: &UnitSource<'_>,
    package_name: &str,
    packages: &ModelPackageInput,
    clauses: OperationClauses,
    imports: Vec<AdmittedImport>,
) -> Result<PackageDeclarations, UnitFailure> {
    let context = fsl_cst::ParserContext::new();
    let (parsed, built) = parse_unit(&context, text, source)?;
    let fixture = FixtureContext::new();
    let models = match fsl_semantics::model::intake::admit_unit(
        &built.selections().models,
        packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    ) {
        Ok(models) => models,
        Err(refusal) => match refusal.cause {
            UnitIntakeCause::Stopped(stop) => return Err(UnitFailure::Stopped(stop)),
            cause => return Err(UnitFailure::Admission(format!("{cause:?}"))),
        },
    };
    let models = match clauses {
        OperationClauses::Parsed => models
            .with_parsed_operation_clauses(|text| {
                fsl_forms::parse_clause_form(
                    &context,
                    text,
                    fsl_cst::SyntaxLimits::default(),
                    fixture.bounds().cancel(),
                )
            })
            .map_err(|refusal| UnitFailure::OperationClauses(format!("{refusal:?}")))?,
        OperationClauses::Unparsed => models,
    };
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        package_name.to_owned(),
        built,
        models,
        imports,
        fixture.bounds(),
        fixture.storage(),
    )
    .map_err(|refusal| UnitFailure::Assembly(format!("{refusal:?}")))
}
