// SPDX-License-Identifier: AGPL-3.0-or-later
//! A runnable `filament.checked-package/v2` producer for downstream readers.
//!
//! [`emit`] reads a complete-V1 (`1-draft`) FSL source file, the domain
//! package documents its `model` declarations select and the library sources
//! its `import`s name, and returns the bytes
//! the spine's parse, select, check and package operations emit for them. It
//! adds no emit logic of its own, so the bytes follow the producer as it
//! changes; nothing here freezes a shape or a digest. The `package_inputs` example is a thin
//! caller of [`run`].
//!
//! Every failure (usage, unreadable file, write failure, refusal) exits with
//! the refusal category's code, 20, as the `fsl` driver does, unless the
//! producer's catalog code belongs to another category (for example 22 for
//! an incomplete result); the stderr diagnostic tells them apart. No bytes
//! are written on failure.
//!
//! The emitted bytes embed the source path exactly as given: the label
//! `source:<path>` feeds the source reference labels.
//! A caller that needs stable bytes passes an identical, fixed,
//! cwd-relative path on every invocation. The same holds for each
//! `--library` path.

use ix_trace_rs::implements;
use std::ffi::OsString;
use std::io::Read as _;
use std::path::{Path, PathBuf};

use filament_contract_model::{ClockConfiguration, ExecutionPoint};
use filament_exact::Cancel;
use filament_semantic_value::catalog::Category;
use fsl_foundation::source::MAX_SOURCE_BYTES;
use fsl_foundation::{Code, SourceIdentity};
use fsl_replay::{
    spine::{
        self, CheckedUnit, DependencyInput, DependencyInputRefusal, ParseRequest, SpineLimits,
        StateClauseExecutionPoints, SuppliedLibrary,
    },
    EmittedUnit, ReplayRefusal,
};
use fsl_semantics::library::LibraryName;

/// The usage line, shown on a malformed command line.
const USAGE: &str = "usage: package_inputs [--model <domain-package-file>]... \
[--library <identity>=<source-file>]... [--execution-points <json-file>] \
[--clock-selections <json-file>] --package-name <name> [--out <path>] <source-file>";

/// Why no bytes were emitted.
#[derive(Debug, thiserror::Error)]
pub enum Error {
    /// The command line is malformed.
    #[error("{USAGE}")]
    Usage,
    /// A named file could not be read.
    #[error("cannot read {path}: {source}")]
    Read {
        /// The file.
        path: String,
        /// The I/O failure.
        source: std::io::Error,
    },
    /// The output path could not be written.
    #[error("cannot write {path}: {source}")]
    Write {
        /// The file.
        path: String,
        /// The I/O failure.
        source: std::io::Error,
    },
    /// The library selection is invalid.
    #[error("{0}")]
    Dependencies(DependencyInputRefusal),
    /// A bounded parse, selection or check stopped without producing output.
    #[error("package producer stopped: {0:?}")]
    Stopped(filament_exact::Stop),
    /// A domain package or library file is over the source-size ceiling.
    #[error("{path} is over the {limit}-byte file ceiling; it is not truncated")]
    TooLarge {
        /// The file.
        path: String,
        /// The ceiling in bytes.
        limit: usize,
    },
    /// An execution-points file is not a JSON object from authored state
    /// clause name to execution point.
    #[error("execution points {path}: {message}")]
    Points {
        /// The file.
        path: String,
        /// What is wrong with it.
        message: String,
    },
    /// A clock-selections file is not a JSON object from authored temporal
    /// clause or compensation template name to clock configuration.
    #[error("clock selections {path}: {message}")]
    Clocks {
        /// The file.
        path: String,
        /// What is wrong with it.
        message: String,
    },
    /// The producer refused the source.
    #[error("{}", without_limit_hint(.0))]
    Producer(Box<ReplayRefusal>),
    /// A temporal clock selection names no temporal or hyper clause of the unit.
    #[error(
        "clock selection {clause:?} names no temporal or hyper clause, or compensation template, of the unit"
    )]
    UnknownClause {
        /// The selected clause name.
        clause: String,
    },
    /// One clock selector names more than one checked declaration.
    #[error("clock selection {clause:?} is ambiguous")]
    AmbiguousClause {
        /// The selector that must identify exactly one declaration.
        clause: String,
    },
    /// Two temporal clock selections name one clause.
    #[error("clock selection {clause:?} is given more than once")]
    DuplicateClause {
        /// The repeated clause name.
        clause: String,
    },
}

impl Error {
    /// The process exit code: the refusing code's category for a producer or
    /// dependency refusal, the refusal category for a usage or file error.
    pub fn exit_code(&self) -> u8 {
        let code: Option<Code> = match self {
            Self::Producer(refusal) => Some(refusal.code()),
            Self::Dependencies(refusal) => Some(refusal.code()),
            Self::Usage
            | Self::Read { .. }
            | Self::Write { .. }
            | Self::TooLarge { .. }
            | Self::Points { .. }
            | Self::Clocks { .. }
            | Self::UnknownClause { .. }
            | Self::AmbiguousClause { .. }
            | Self::DuplicateClause { .. } => None,
            Self::Stopped(stop) => {
                fsl_foundation::stop_record::StopRecord::from_kernel(
                    stop.clone(),
                    "package.input",
                )
                .ok()
                .map(|record| fsl_replay_base::shared_wire::diagnostic::stop_catalog(&record).0)
            }
        };
        code.map_or(Category::Refusal.exit_code(), |code| {
            code.category().exit_code()
        })
    }
}

/// The clock configuration of one `temporal` clause, selected by the
/// clause's authored name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClockSelection {
    /// The exact authored clause name.
    pub clause: String,
    /// The clock configuration the clause's temporal profile takes.
    pub clock: ClockConfiguration,
}

/// One parsed command line.
#[derive(Debug, Eq, PartialEq)]
pub struct Request {
    /// The `1-draft` source file.
    pub source: PathBuf,
    /// The package's manifest name.
    pub package_name: String,
    /// Domain package documents, in the order given.
    pub models: Vec<PathBuf>,
    /// Library sources: the identity an `import` names, and the file.
    pub libraries: Vec<(String, PathBuf)>,
    /// A JSON file of accepted state-clause execution points (FR-104-AC-15):
    /// an object from exact authored clause name to an execution point such
    /// as `{"kind": "post", "operation": "set"}`.
    pub execution_points: Option<PathBuf>,
    /// The clock configuration of each temporal clause or compensation
    /// template whose profile takes one, in the order given. On the command
    /// line, `--clock-selections` names a JSON object from authored name to
    /// clock configuration, read when the line is parsed.
    pub temporal_selections: Vec<ClockSelection>,
    /// Where to write the bytes instead of stdout.
    pub out: Option<PathBuf>,
}

impl Request {
    /// Parse `arguments` (without the program name), reading the
    /// `--clock-selections` file if one is named.
    #[ix_trace_rs::string_edge]
    pub fn parse(arguments: &[OsString]) -> Result<Self, Error> {
        let mut models = Vec::new();
        let mut libraries = Vec::new();
        let mut out = None;
        let mut execution_points = None;
        let mut clocks = None;
        let mut source = None;
        let mut package_name = None;
        let mut rest = arguments.iter();
        while let Some(argument) = rest.next() {
            match argument.to_str() {
                Some("--model") => models.push(PathBuf::from(rest.next().ok_or(Error::Usage)?)),
                Some("--library") => {
                    let pair = rest.next().and_then(|pair| pair.to_str());
                    let (identity, file) =
                        pair.and_then(|p| p.split_once('=')).ok_or(Error::Usage)?;
                    libraries.push((identity.to_owned(), PathBuf::from(file)));
                }
                Some("--execution-points") if execution_points.is_none() => {
                    execution_points = Some(PathBuf::from(rest.next().ok_or(Error::Usage)?));
                }
                Some("--clock-selections") if clocks.is_none() => {
                    clocks = Some(PathBuf::from(rest.next().ok_or(Error::Usage)?));
                }
                Some("--package-name") if package_name.is_none() => {
                    package_name = Some(
                        rest.next()
                            .and_then(|name| name.to_str())
                            .filter(|name| !name.is_empty())
                            .ok_or(Error::Usage)?
                            .to_owned(),
                    );
                }
                Some("--out") if out.is_none() => {
                    out = Some(PathBuf::from(rest.next().ok_or(Error::Usage)?));
                }
                Some(option) if option.starts_with("--") => return Err(Error::Usage),
                _ if source.is_none() => source = Some(PathBuf::from(argument)),
                _ => return Err(Error::Usage),
            }
        }
        let source = source.ok_or(Error::Usage)?;
        let package_name = package_name.ok_or(Error::Usage)?;
        let temporal_selections = clocks
            .as_deref()
            .map(read_clock_selections)
            .transpose()?
            .unwrap_or_default();
        Ok(Self {
            source,
            package_name,
            models,
            libraries,
            execution_points,
            temporal_selections,
            out,
        })
    }
}

/// The producer's refusal text without its trailing "raise it with
/// `--limit ...`" hint, which names a flag this tool does not have. The
/// refusal itself, its code and its category are unchanged.
fn without_limit_hint(refusal: &ReplayRefusal) -> String {
    let text = refusal.to_string();
    match text.find("; raise it with") {
        Some(at) => text[..at].to_owned(),
        None => text,
    }
}

/// Read at most the source ceiling plus one byte, as the `fsl` driver does, so an
/// oversized file reaches the producer's own size refusal without an
/// unbounded read.
///
/// With `refuse_over_cap`, a file over the ceiling is an explicit
/// [`Error::TooLarge`] rather than truncated bytes (a domain package or
/// library would otherwise fail later as a digest or import refusal); the
/// source passes `false` and leaves the refusal to the producer.
fn read(path: &Path, refuse_over_cap: bool) -> Result<Vec<u8>, Error> {
    let failed = |source| Error::Read {
        path: path.display().to_string(),
        source,
    };
    let file = std::fs::File::open(path).map_err(failed)?;
    let ceiling = u64::try_from(MAX_SOURCE_BYTES).unwrap_or(u64::MAX);
    let mut bytes = Vec::new();
    file.take(ceiling.saturating_add(1))
        .read_to_end(&mut bytes)
        .map_err(failed)?;
    if refuse_over_cap && bytes.len() > MAX_SOURCE_BYTES {
        return Err(Error::TooLarge {
            path: path.display().to_string(),
            limit: MAX_SOURCE_BYTES,
        });
    }
    Ok(bytes)
}

/// The labels a file is compiled under: its own path names it, so a caller
/// supplies no identity of its own.
fn identity(kind: &str, path: &Path) -> SourceIdentity {
    SourceIdentity::new("local", format!("{kind}:{}", path.display()))
}

/// A points or clock-selections file's object, from authored name to value,
/// in file order, read so a repeated name is detected rather than silently
/// last-wins.
struct NamedEntries(Vec<(String, serde_json::Value)>);

impl<'de> serde::Deserialize<'de> for NamedEntries {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Visitor;
        impl<'de> serde::de::Visitor<'de> for Visitor {
            type Value = NamedEntries;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("an object keyed by authored name")
            }
            fn visit_map<M: serde::de::MapAccess<'de>>(
                self,
                mut map: M,
            ) -> Result<NamedEntries, M::Error> {
                let mut entries: Vec<(String, serde_json::Value)> = Vec::new();
                while let Some((name, point)) = map.next_entry::<String, serde_json::Value>()? {
                    if entries.iter().any(|(seen, _)| *seen == name) {
                        return Err(serde::de::Error::custom(format!(
                            "{name:?} is given more than once"
                        )));
                    }
                    entries.push((name, point));
                }
                Ok(NamedEntries(entries))
            }
        }
        deserializer.deserialize_map(Visitor)
    }
}

/// The accepted execution points `path` holds, keyed by authored clause name.
/// An empty object, a repeated clause name, an unknown `kind` or a member the
/// point does not define is an [`Error::Points`] refusal; whether a clause
/// exists, accepts its point and the anchor name is well formed is the
/// checker's, reported as [`Error::Producer`].
fn execution_points(path: &Path) -> Result<StateClauseExecutionPoints, Error> {
    let bad = |message: String| Error::Points {
        path: path.display().to_string(),
        message,
    };
    let bytes = read(path, true)?;
    let NamedEntries(entries) = serde_json::from_slice(&bytes).map_err(|e| bad(e.to_string()))?;
    if entries.is_empty() {
        return Err(bad("no execution points".to_owned()));
    }
    let mut points = StateClauseExecutionPoints::new();
    for (clause, wire) in entries {
        let point: ExecutionPoint =
            serde_json::from_value(wire).map_err(|e| bad(format!("{clause}: {e}")))?;
        points.insert(clause, point);
    }
    Ok(points)
}

/// The clock selections `path` holds: an object from the authored name of a
/// `temporal` clause or `compensate` template to its clock configuration in
/// the `TemporalBinding` `clock` wire form, in file order. An empty object, a
/// repeated name, an unknown `kind` or a member the configuration does not
/// define is an [`Error::Clocks`] refusal; whether the name exists is
/// [`Error::UnknownClause`], reported when the request is compiled.
fn read_clock_selections(path: &Path) -> Result<Vec<ClockSelection>, Error> {
    let bad = |message: String| Error::Clocks {
        path: path.display().to_string(),
        message,
    };
    let bytes = read(path, true)?;
    let NamedEntries(entries) = serde_json::from_slice(&bytes).map_err(|e| bad(e.to_string()))?;
    if entries.is_empty() {
        return Err(bad("no clock selections".to_owned()));
    }
    entries
        .into_iter()
        .map(|(clause, wire)| {
            let clock: ClockConfiguration =
                serde_json::from_value(wire).map_err(|e| bad(format!("{clause}: {e}")))?;
            Ok(ClockSelection { clause, clock })
        })
        .collect()
}

/// What one compile read and produced: the exact bytes of every input, the
/// in-process checked unit and its emitted package.
#[derive(Debug)]
pub(crate) struct EmittedPackageInputs {
    /// The unit's source bytes.
    pub(crate) source: Vec<u8>,
    /// The domain package documents, in request order.
    pub(crate) models: Vec<Vec<u8>>,
    /// The supplied libraries with the bytes they were compiled from.
    pub(crate) libraries: Vec<SuppliedLibrary>,
    /// FR-056's package input: the domain package documents by the identity
    /// each declares.
    pub(crate) packages: fsl_semantics::model::intake::ModelPackageInput,
    /// The accepted state-clause execution points the unit was checked with.
    pub(crate) points: StateClauseExecutionPoints,
    /// The checked unit the package was emitted from.
    pub(crate) checked: CheckedUnit,
    /// `fsl_replay::source_inventory::fsl_inventory` over the check outcome
    /// with the formal identity of the source path (FR-517).
    pub(crate) inventory:
        Result<filament_contract_model::source_obligation::SourceInventoryOutcome, InventoryError>,
    /// The ceiling on each package emission the handoff writer makes
    /// (`emit.output_bytes`).
    pub(crate) emit: fsl_package_base::EmitLimits,
    /// The emitted package and the evidence its reader needs.
    pub(crate) emitted: EmittedUnit,
}

/// Why a unit has no source inventory.
#[derive(Debug, thiserror::Error)]
pub(crate) enum InventoryError {
    /// The file name is not a `SourceDocumentId`.
    #[error("{0:?}")]
    SourceDocument(filament_contract_model::Diagnostic),
    /// Revision 1 is not a `SourceRevision`.
    #[error("{0:?}")]
    SourceRevision(filament_contract_model::Diagnostic),
    /// The check outcome has no inventory rows.
    #[error("{0}")]
    Refused(fsl_replay::source_inventory::InventoryRefusal),
}

/// The formal identity of the unit at `path` (FR-517 "The inventory file"):
/// the file name with every character outside the `SourceDocumentId`
/// alphabet replaced by `_`, prefixed with `u` unless it starts with an ASCII
/// letter; revision 1.
fn formal_identity(path: &Path) -> Result<filament_contract_model::SourceIdentity, InventoryError> {
    let name = path
        .file_name()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_default();
    let mut document: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-') {
                c
            } else {
                '_'
            }
        })
        .collect();
    if !document.starts_with(|c: char| c.is_ascii_alphabetic()) {
        document.insert(0, 'u');
    }
    let document = filament_contract_model::SourceDocumentId::new(document)
        .map_err(InventoryError::SourceDocument)?;
    let revision =
        filament_contract_model::SourceRevision::new(1).map_err(InventoryError::SourceRevision)?;
    Ok(filament_contract_model::SourceIdentity::new(
        document, revision,
    ))
}

/// The refusal a failed stage becomes.
fn refusal(failure: spine::FrontEndFailure) -> Error {
    use fsl_semantics::model::intake::{UnitIntakeCause, UnitIntakeRefusal};

    match failure {
        fsl_foundation::diagnostic::StageFailure::Cancelled(cause) => {
            Error::Stopped(filament_exact::Stop::Cancelled { cause })
        }
        failure => match spine::refusal_or_fault(failure) {
            Ok(refusal) => match *refusal {
                spine::CompileRefusal::Intake {
                    refusal:
                        UnitIntakeRefusal {
                            cause: UnitIntakeCause::Stopped(stop),
                            ..
                        },
                    ..
                } => Error::Stopped(stop),
                spine::CompileRefusal::Emit(fsl_package::EmitRefusal::Stopped(stop), _) => {
                    Error::Stopped(*stop)
                }
                other => Error::Producer(Box::new(ReplayRefusal::Recompile {
                    refusal: Box::new(other),
                    pointer: None,
                })),
            },
            Err(spine::FrontEndStop::Cancelled(cause)) => {
                Error::Stopped(filament_exact::Stop::Cancelled { cause })
            }
            Err(spine::FrontEndStop::Kernel(stop)) => Error::Stopped(stop),
            Err(spine::FrontEndStop::Fault(fault)) => {
                Error::Producer(Box::new(ReplayRefusal::Fault(fault)))
            }
        },
    }
}

/// The bytes and parameters one compile reads: the unit's source path and
/// bytes, the domain package documents, the supplied libraries, the package
/// name, the accepted execution points and the clock selections.
pub(crate) struct Inputs {
    /// The path the unit is labelled and displayed by.
    pub(crate) source_path: PathBuf,
    /// The source's caller-selected identity when replaying a command handoff.
    /// Standalone emit requests derive the local identity from the path.
    pub(crate) source_identity: Option<SourceIdentity>,
    /// The unit's bytes.
    pub(crate) source: Vec<u8>,
    /// The domain package documents, in request order.
    pub(crate) models: Vec<Vec<u8>>,
    /// The supplied libraries with their bytes.
    pub(crate) libraries: Vec<SuppliedLibrary>,
    /// The package's manifest name.
    pub(crate) package_name: String,
    /// The accepted state-clause execution points.
    pub(crate) points: StateClauseExecutionPoints,
    /// The clock selections, in request order.
    pub(crate) temporal_selections: Vec<ClockSelection>,
    /// The compile's stage limits.
    pub(crate) limits: SpineLimits,
}

/// A library supplied as `identity`, read from `path` as `bytes`.
pub(crate) fn supplied_library(identity: String, path: &Path, bytes: Vec<u8>) -> SuppliedLibrary {
    supplied_library_from(identity, self::identity("library", path), path, bytes)
}

/// A library supplied as `identity`, labelled `source` and read from `path` as
/// `bytes`.
#[implements("FR-517-AC-35")]
pub(crate) fn supplied_library_from(
    identity: String,
    source: SourceIdentity,
    path: &Path,
    bytes: Vec<u8>,
) -> SuppliedLibrary {
    SuppliedLibrary {
        identity,
        source,
        path: path.display().to_string(),
        bytes,
    }
}

/// Read every file `request` names.
fn read_inputs(request: &Request) -> Result<Inputs, Error> {
    let source = read(&request.source, false)?;
    let models = request
        .models
        .iter()
        .map(|path| read(path, true))
        .collect::<Result<Vec<_>, _>>()?;
    let libraries = request
        .libraries
        .iter()
        .map(|(library, path)| Ok(supplied_library(library.clone(), path, read(path, true)?)))
        .collect::<Result<Vec<_>, Error>>()?;
    let points = request
        .execution_points
        .as_deref()
        .map(execution_points)
        .transpose()?
        .unwrap_or_default();
    Ok(Inputs {
        source_path: request.source.clone(),
        source_identity: None,
        source,
        models,
        libraries,
        package_name: request.package_name.clone(),
        points,
        temporal_selections: request.temporal_selections.clone(),
        limits: SpineLimits::default(),
    })
}

/// Read `request`'s inputs and run the spine over them: parse, select, check
/// and emit, with each temporal clock selection joined to its clause.
#[ix_trace_rs::implements("NFR-141-AC-10")]
pub(crate) fn compile(
    parser: &fsl_cst::ParserContext,
    request: &Request,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<EmittedPackageInputs, Error> {
    exec.bounds().poll().map_err(Error::Stopped)?;
    compile_inputs_using(parser, read_inputs(request)?, exec, |_| false)
}

/// Run the spine over `inputs`.
///
/// This is the spine pipeline `fsl_replay::compile_package` runs
/// (`fsl-command/tests/it/emit_checked_v2.rs` compares the two byte for byte), split at the
/// checked unit so the writer can keep it. The unit-owner check
/// (`DependencyInput::check_unit_owner`) runs inside the check stage. A
/// clock selection joins only to a clause of the unit itself: a library's
/// clause that needs a clock is refused by emission.
#[ix_trace_rs::implements("NFR-141-AC-10")]
pub(crate) fn compile_inputs(
    parser: &fsl_cst::ParserContext,
    inputs: Inputs,
) -> Result<EmittedPackageInputs, Error> {
    compile_inputs_with_cancel(parser, inputs, &Cancel::new())
}

pub(crate) fn compile_inputs_with_cancel(
    parser: &fsl_cst::ParserContext,
    inputs: Inputs,
    cancel: &Cancel,
) -> Result<EmittedPackageInputs, Error> {
    let bounds = fsl_replay_spine::route::route_bounds(fsl_replay_base::limits::default_value_limits(), cancel);
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    compile_inputs_using(parser, inputs, &exec, |_| false)
}

/// Emit a selected source plan with the original model-supplied step clock.
#[implements("FR-640-AC-7", "FR-1012-AC-15", "FR-1012-AC-21")]
pub(crate) fn compile_synthesis_inputs(
    parser: &fsl_cst::ParserContext,
    inputs: Inputs,
    declaration: Option<&str>,
    cancel: &Cancel,
) -> Result<EmittedPackageInputs, Error> {
    let bounds = fsl_replay_spine::route::route_bounds(fsl_replay_base::limits::default_value_limits(), cancel);
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    compile_inputs_using(parser, inputs, &exec, |checked| {
        let graph = checked.package().checker_record();
        match declaration {
            Some(name) => graph
                .syntheses()
                .iter()
                .any(|item| item.name() == name && item.plan().is_some()),
            None => {
                matches!(graph.syntheses(), [item] if item.plan().is_some())
                    && graph.hybrid_syntheses().is_empty()
            }
        }
    })
}

#[implements("NFR-141-AC-10", "FR-640-AC-7", "FR-1012-AC-15")]
fn compile_inputs_using(
    parser: &fsl_cst::ParserContext,
    inputs: Inputs,
    exec: &fsl_foundation::exec::Exec<'_>,
    model_step_policies: impl FnOnce(&CheckedUnit) -> bool,
) -> Result<EmittedPackageInputs, Error> {
    let Inputs {
        source_path,
        source_identity,
        source,
        models,
        libraries,
        package_name,
        points,
        temporal_selections,
        limits,
    } = inputs;
    let dependencies = DependencyInput::new(libraries.clone()).map_err(Error::Dependencies)?;
    let cancel = exec.bounds().cancel();
    let unit = source_identity.unwrap_or_else(|| identity("source", &source_path));
    let path = source_path.display().to_string();
    let package = LibraryName::new(package_name)
        .map_err(|invalid| Error::Producer(Box::new(ReplayRefusal::InvalidPackageName(invalid))))?;
    let packages = fsl_model_intake::package_input(
        models.iter().map(Vec::as_slice),
        exec.bounds(),
        exec.storage().budget(),
    )
    .map_err(|failure| match failure {
        fsl_semantics::model::intake::ReadFailure::Refused(refused) => {
            Error::Producer(Box::new(ReplayRefusal::DomainPackages(Box::new(refused))))
        }
        fsl_semantics::model::intake::ReadFailure::Stopped(stop) => Error::Stopped(stop),
    })?;
    let parsed = spine::parse_with_context(
        &ParseRequest {
            source: &unit,
            path: &path,
            bytes: &source,
        },
        limits.source,
        cancel,
        parser,
    )
    .map_err(refusal)?
    .into_value();
    let admitted = spine::select(
        &parsed,
        &packages,
        limits.model,
        exec.bounds(),
        exec.storage().budget(),
    )
    .map_err(refusal)?
    .into_value();
    let outcome: Result<_, spine::FrontEndFailure> = spine::check(
        fsl_replay::spine::CheckSubject {
            parsed: &parsed,
            execution_points: Some(&points),
        },
        fsl_replay::spine::UnitCheckOptions {
            temporal_selections: &clause_clock_selections(&parsed, &temporal_selections),
            ..fsl_replay::spine::UnitCheckOptions::new(
                package.as_str().to_owned(),
                &admitted,
                &dependencies,
                limits,
                exec.bounds(),
                exec.storage().budget(),
            )
        },
    );
    let inventory = formal_identity(&source_path).and_then(|formal| {
        fsl_replay::source_inventory::fsl_inventory(Some(&parsed), &outcome, &formal)
            .map_err(InventoryError::Refused)
    });
    let checked = outcome
        .map_err(refusal)?
        .into_value();
    let selections = clock_selections_using(
        &checked,
        &temporal_selections,
        model_step_policies(&checked),
    )?;
    let emitted =
        spine::package_with_temporal_selections(&checked, &selections, limits.package, cancel)
            .map_err(refusal)?
            .into_value();
    Ok(EmittedPackageInputs {
        source,
        models,
        libraries,
        packages,
        points,
        checked,
        inventory,
        emit: limits.package.emit(),
        emitted,
    })
}

/// Join each named clock selection to the parsed `temporal` clause of that
/// name, so S3 converts the clause's `duration` windows to its clock unit
/// (FR-337 "Aggregate formula emission"). A name no clause declares joins
/// nothing here; [`clock_selections`] refuses it after the check.
fn clause_clock_selections(
    parsed: &spine::ParsedUnitSource,
    selections: &[ClockSelection],
) -> Vec<fsl_package_base::TemporalClockSelection> {
    selections
        .iter()
        .filter_map(|selection| {
            if !matches!(
                selection.clock,
                filament_contract_model::ClockConfiguration::TimestampedEvent { .. }
            ) {
                return None;
            }
            let form = parsed.unit().forms().iter().find(|form| {
                matches!(form.form(), fsl_forms::DeclarationForm::Temporal(_))
                    && form.declared_name() == Some(selection.clause.as_str())
            })?;
            Some(fsl_package::temporal_clock_selection(
                parsed.source().reference().clone(),
                form.span(),
                selection.clock.clone(),
            ))
        })
        .collect()
}

/// Join each named clock selection to the checked temporal clause or
/// compensation template of that name.
pub(crate) fn clock_selections(
    checked: &CheckedUnit,
    selections: &[ClockSelection],
) -> Result<Vec<fsl_package_base::TemporalClockSelection>, Error> {
    clock_selections_using(checked, selections, false)
}

#[ix_trace_rs::string_edge]
#[implements("FR-640-AC-7", "FR-1012-AC-15", "FR-1012-AC-21")]
fn clock_selections_using(
    checked: &CheckedUnit,
    selections: &[ClockSelection],
    model_step_policies: bool,
) -> Result<Vec<fsl_package_base::TemporalClockSelection>, Error> {
    let clauses = checked.package().checked().temporal_clauses();
    let mut joined = Vec::with_capacity(selections.len());
    for (position, selection) in selections.iter().enumerate() {
        if selections[..position]
            .iter()
            .any(|earlier| earlier.clause == selection.clause)
        {
            return Err(Error::DuplicateClause {
                clause: selection.clause.clone(),
            });
        }
        let graph = checked.package().checker_record();
        let mut spans = clauses
            .iter()
            .zip(graph.temporal_clause_facts())
            .filter(|(node, _)| node.clause().name() == selection.clause)
            .map(|(_, facts)| facts.span())
            .chain(
                graph
                    .checked()
                    .hyper_clauses()
                    .iter()
                    .zip(graph.hyper_clause_facts())
                    .filter(|(hyper, _)| hyper.name() == selection.clause)
                    .map(|(_, facts)| facts.span()),
            )
            .chain(
                graph
                    .checked()
                    .protocols()
                    .iter()
                    .zip(graph.protocol_facts())
                    .flat_map(|(protocol, facts)| {
                        protocol
                            .obligations()
                            .compensations()
                            .iter()
                            .enumerate()
                            .filter(|(_, template)| template.name() == selection.clause)
                            .filter_map(move |(index, _)| facts.compensation_span(index))
                    }),
            )
            .chain(
                graph
                    .checked()
                    .protocols()
                    .iter()
                    .zip(graph.protocol_facts())
                    .flat_map(|(protocol, facts)| {
                        protocol
                            .awaits()
                            .iter()
                            .enumerate()
                            .filter(move |(_, awaited)| {
                                format!("await {}::{}", protocol.name(), awaited.name())
                                    == selection.clause
                            })
                            .filter_map(move |(index, _)| facts.await_span(index))
                    }),
            );
        let span = spans.next().ok_or_else(|| Error::UnknownClause {
            clause: selection.clause.clone(),
        })?;
        if spans.next().is_some() {
            return Err(Error::AmbiguousClause {
                clause: selection.clause.clone(),
            });
        }
        if let Some(hyper) = checked
            .package()
            .checked()
            .hyper_clauses()
            .iter()
            .find(|hyper| hyper.name() == selection.clause)
        {
            // One request clock cannot serve traces over different models
            // (FR-517, FR-640): each trace's clock is derived from its model.
            let mut aliases = Vec::new();
            for quantifier in hyper.quantifiers() {
                if !aliases.contains(&quantifier.model_alias()) {
                    aliases.push(quantifier.model_alias());
                }
            }
            if aliases.len() > 1 {
                return Err(per_trace_clocks(checked, &selection.clause, span));
            }
            // FR-640: one row per quantified trace, each with the one
            // clock its single model reads.
            for quantifier in hyper.quantifiers() {
                let traced = fsl_package::temporal_clock_selection(
                    checked.source().reference().clone(),
                    span,
                    selection.clock.clone(),
                );
                joined.push(
                    fsl_package_base::internal::temporal_clock_selection_with_trace(
                        traced,
                        Some(quantifier.variable().into()),
                    ),
                );
            }
            continue;
        }
        joined.push(fsl_package::temporal_clock_selection(
            checked.source().reference().clone(),
            span,
            selection.clock.clone(),
        ));
    }
    // A hyper clause's model-derived selections (FR-640) are not written to a
    // handoff: derive them as the compile does, for each hyper clause no name
    // selects.
    let graph = checked.package().checker_record();
    let hypers = graph
        .checked()
        .hyper_clauses()
        .iter()
        .zip(graph.hyper_clause_facts());
    let derived = spine::request_model_selections(checked.package()).map_err(|refusal| {
        Error::Producer(Box::new(ReplayRefusal::Recompile {
            refusal,
            pointer: None,
        }))
    })?;
    let named: Vec<fsl_foundation::Span> = joined
        .iter()
        .map(|held| fsl_package_base::internal::temporal_clock_selection_fields(held).3)
        .collect();
    for selection in derived {
        let (clock, _, source, span, trace) =
            fsl_package_base::internal::temporal_clock_selection_fields(&selection);
        let hyper = hypers.clone().any(|(_, facts)| facts.span() == span);
        let step_policy = model_step_policies
            && source == checked.source().reference()
            && trace.is_none()
            && matches!(clock, ClockConfiguration::EventPosition { .. })
            && clauses
                .iter()
                .zip(graph.temporal_clause_facts())
                .any(|(node, facts)| {
                    facts.span() == span && node.clause().clock() == "model-steps"
                });
        if (hyper || step_policy) && !named.contains(&span) {
            joined.push(selection);
        }
    }
    Ok(joined)
}

/// The refusal of an explicit clause-name clock selection for a hyper clause
/// whose quantified traces range over more than one model (FR-517).
fn per_trace_clocks(checked: &CheckedUnit, clause: &str, span: fsl_foundation::Span) -> Error {
    let region = fsl_foundation::source::provenance::SourceRegion::new(
        checked.source().reference().clone(),
        span.start as u64,
        span.end as u64,
    )
    .ok();
    Error::Producer(Box::new(ReplayRefusal::Recompile {
        refusal: Box::new(spine::CompileRefusal::Emit(
            fsl_package_base::EmitRefusal::PerTraceClockConfigurations {
                declaration: clause.to_owned(),
            },
            region,
        )),
        pointer: None,
    }))
}

#[cfg(feature = "test-support")]
/// Emit the `filament.checked-package/v2` bytes of `request`'s source through
/// the spine's parse, select, check and package operations.
pub fn emit(request: &Request) -> Result<Vec<u8>, Error> {
    let parser = fsl_cst::ParserContext::new();
    Ok(compile_inputs(&parser, read_inputs(request)?)?
        .emitted
        .package()
        .bytes()
        .to_vec())
}

#[cfg(test)]
mod refusal_tests {
    use super::{refusal, Error, ReplayRefusal};
    use fsl_foundation::diagnostic::StageFailure;
    use fsl_replay::spine::FrontEndFailure;
    use filament_exact::{CancelCause, PhysicalStop, Stop};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-276-AC-5", "FR-277-AC-4")]
    fn refusal_preserves_front_end_cancel_kernel_stop_and_fault() {
        let cancelled: FrontEndFailure = StageFailure::Cancelled(CancelCause::Deadline);
        assert!(matches!(
            refusal(cancelled),
            Error::Stopped(Stop::Cancelled {
                cause: CancelCause::Deadline
            })
        ));

        let kernel_stop = Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: 23,
        });
        let stopped: FrontEndFailure = StageFailure::Stopped(kernel_stop.clone());
        assert!(matches!(
            refusal(stopped),
            Error::Stopped(actual) if actual == kernel_stop
        ));

        let failed: FrontEndFailure = StageFailure::Fault(
            filament_semantic_value::catalog::InternalFault::new(
                "package-inputs-test",
                "front-end-fault",
            ),
        );
        let Error::Producer(refusal) = refusal(failed) else {
            panic!("a front-end fault remains a typed producer refusal");
        };
        assert!(matches!(
            *refusal,
            ReplayRefusal::Fault(fault)
                if fault.stage() == "package-inputs-test"
                    && fault.invariant() == "front-end-fault"
        ));
    }
}

#[cfg(feature = "test-support")]
/// Parse `arguments`, emit, and write the bytes to `--out` or `stdout`.
pub fn run(arguments: &[OsString], stdout: &mut impl std::io::Write) -> Result<(), Error> {
    let request = Request::parse(arguments)?;
    let bytes = emit(&request)?;
    match &request.out {
        Some(path) => std::fs::write(path, &bytes).map_err(|source| Error::Write {
            path: path.display().to_string(),
            source,
        }),
        None => stdout.write_all(&bytes).map_err(|source| Error::Write {
            path: "<stdout>".to_owned(),
            source,
        }),
    }
}
