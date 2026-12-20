// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-340: `cargo xtask refinement versioning <corpus>`. For every pair of
//! revisions of one specification in a corpus, runs each case through
//! `fsl_replay::spine::run_clause` against the prior and the superseding
//! revision, classifies each run (FR-342), compares the two classes (FR-343)
//! and returns the report (FR-344).
//!
//! The gate reaches compile and evaluation only through `run_clause`
//! (FR-340-CON-1). It reads every byte from the files a pair's `pair.json`
//! names and nothing else: no environment variable, clock or search location.
//! A path is relative to the pair's directory, or `repo:` followed by a path
//! relative to the repository root, which names an existing repository
//! example in place instead of copying it.
//!
//! A case holds one selection (the FR-312 `clause`, `frame` or `function`
//! member shape), `observations` naming the snapshot and invocation files it
//! reads by key, and optionally any of `limits`, `observation_limits`,
//! `model_limits` and `accounting`. `limits` and `model_limits` map FR-255
//! setting names to bounds and `accounting` maps counter names to bounds;
//! `observation_limits` takes `document_bytes`, `objects_per_document`,
//! `values_per_document` and `post_state`.

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Component, Path, PathBuf};

use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::{AccountingSetting, Setting, SettingLimits, Source, SourceIdentity};
use fsl_replay::shared_wire::LocatedReason;
use fsl_replay::spine::{
    classify_clause_run, read_clause_run_request, AnchorWire, Classification, ClauseRunRefusal,
    ClauseRunRequest, ClauseRunSelectionWire, ClauseRunSource, ClauseRunStage, DependencyInput,
    ObservationLimitsWire, RefinementClass, SpineLimits, SuppliedLibrary, SuppliedObservation,
};
use fsl_replay_base::limits::ValueLimitsExt;
use fsl_replay_spine::spine::ClauseRequestParts;
use fsl_semantics::model::observation::ObservationLimits;
use ix_trace_rs::implements;
use serde::Deserialize;

use super::compare::{compare, CaseResult, SelectionKind, Side};
use super::report::{
    limit_reports, AnchorName, ArgumentName, CaseEntry, CaseName, CorpusFailure, ObjectName,
    PairFailure, Report, SelectionName, SideName, SideReport,
};

/// The file a pair is read from, inside the pair's directory.
const PAIR_FILE: &str = "pair.json";

/// The prefix of a path relative to the repository root.
const REPOSITORY_PREFIX: &str = "repo:";

/// `pair.json`: exactly these members.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PairFile {
    prior: SourceFile,
    superseding: SourceFile,
    packages: Vec<String>,
    dependencies: Vec<DependencyFile>,
    cases: Vec<CaseFile>,
}

/// A unit source and its two FR-001 labels.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceFile {
    path: String,
    authority: String,
    identity: String,
}

/// One FR-099 dependency input: a library identity and its source.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DependencyFile {
    library: String,
    path: String,
    authority: String,
    identity: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CaseFile {
    selection: ClauseRunSelectionWire,
    observations: BTreeMap<String, String>,
    #[serde(default)]
    limits: BTreeMap<String, u64>,
    #[serde(default)]
    observation_limits: Option<ObservationLimitsWire>,
    #[serde(default)]
    model_limits: BTreeMap<String, u64>,
    #[serde(default)]
    accounting: BTreeMap<String, u64>,
}

/// What is wrong with one pair. Rendered into the pair's tool-failure result.
#[derive(Debug, thiserror::Error)]
pub(crate) enum PairDefect {
    #[error("cannot read {path}: {source}")]
    Read { path: String, source: io::Error },
    #[error("{0}")]
    Json(#[from] serde_json::Error),
    #[error("{path} is an absolute path")]
    AbsolutePath { path: String },
    #[error("{path} resolves outside the pair directory")]
    OutsidePair { path: String },
    #[error(
        "the prior source is {prior_authority}/{prior_identity} and the superseding source is \
         {superseding_authority}/{superseding_identity}; the two units are revisions of one \
         specification"
    )]
    IdentityMismatch {
        prior_authority: String,
        prior_identity: String,
        superseding_authority: String,
        superseding_identity: String,
    },
    #[error("cases is empty")]
    NoCases,
    #[error("{path}: {message}")]
    Source { path: String, message: String },
    #[error("dependencies: {0}")]
    Dependencies(String),
    #[error("packages: {0}")]
    Packages(String),
}

/// One revision of the specification as the gate receives it: the unit's
/// identity labels, its path label and its bytes, held in memory (FSpec
/// FR-452 "Inputs").
pub(crate) struct SourceProvision {
    pub(crate) identity: SourceIdentity,
    pub(crate) path: String,
    pub(crate) bytes: Vec<u8>,
}

impl SourceProvision {
    fn source(&self) -> ClauseRunSource {
        ClauseRunSource::Program {
            identity: self.identity.clone(),
            path: self.path.clone(),
            bytes: self.bytes.clone(),
        }
    }
}

/// The case member a request cannot be formed from.
#[derive(Clone, Debug, thiserror::Error)]
#[error("cases[{index}].{member}: {reason}")]
struct CaseDefect {
    index: usize,
    member: String,
    reason: String,
}

/// The two directories a path is resolved against.
struct Roots {
    pair: PathBuf,
    repository: PathBuf,
}

/// One case as the gate receives it: the wire form of its selection and
/// limits, and its observation documents read, or the member they cannot be
/// read from.
pub(crate) struct CaseProvision {
    file: CaseFile,
    observations: Result<BTreeMap<String, SuppliedObservation>, CaseDefect>,
}

/// The two source provisions of a revision pair, the packages and
/// dependencies they are checked with, and its cases (FSpec FR-452
/// "Inputs"). The directory reader builds it from `pair.json`;
/// [`compare_pair`] consumes it and reads no file.
pub(crate) struct RevisionPair {
    pub(crate) prior: SourceProvision,
    pub(crate) superseding: SourceProvision,
    pub(crate) packages: Vec<Vec<u8>>,
    pub(crate) dependencies: Vec<SuppliedLibrary>,
    pub(crate) cases: Vec<CaseProvision>,
}

/// One side's run: the stage it settled at and its classification.
struct Observed {
    stage: ClauseRunStage,
    classification: Classification,
}

/// FR-340: run the gate over `corpus`.
pub fn run(corpus: &Path, repository: &Path) -> Report {
    let directories = match pair_directories(corpus) {
        Ok(directories) if directories.is_empty() => {
            return corpus_failure(corpus, "the corpus holds no pair subdirectory".to_owned());
        }
        Ok(directories) => directories,
        Err(error) => {
            return corpus_failure(
                corpus,
                format!("the corpus cannot be read as a directory: {error}"),
            );
        }
    };
    let mut failures = Vec::new();
    let mut entries = Vec::new();
    for directory in directories {
        let label = pair_label(&directory);
        match load_pair(&directory, repository) {
            Ok(pair) => match compare_pair(pair) {
                Ok(compared) => entries.extend(compared),
                Err(defect) => failures.push(PairFailure::new(label, defect.to_string())),
            },
            Err(defect) => failures.push(PairFailure::new(label, defect.to_string())),
        }
    }
    Report::new(Vec::new(), failures, entries)
}

fn corpus_failure(corpus: &Path, defect: String) -> Report {
    Report::new(
        vec![CorpusFailure::new(corpus.display().to_string(), defect)],
        Vec::new(),
        Vec::new(),
    )
}

/// Every immediate subdirectory of `corpus`, in name order.
fn pair_directories(corpus: &Path) -> io::Result<Vec<PathBuf>> {
    let mut directories = Vec::new();
    for entry in fs::read_dir(corpus)? {
        let path = entry?.path();
        if path.is_dir() {
            directories.push(path);
        }
    }
    directories.sort();
    Ok(directories)
}

/// A pair's `pair.json` path relative to the corpus.
fn pair_label(directory: &Path) -> String {
    let name = directory.file_name().unwrap_or(directory.as_os_str());
    Path::new(name).join(PAIR_FILE).display().to_string()
}

/// Run every case of one revision pair against both revisions and compare each
/// with FR-343's table (FSpec FR-452-AC-1, AC-2, AC-7). The pair is in memory:
/// a pair whose sources, packages or dependencies are refused is the pair's
/// defect, and a case that cannot be formed is that case's.
#[implements("FR-343-AC-1")]
pub(crate) fn compare_pair(pair: RevisionPair) -> Result<Vec<CaseEntry>, PairDefect> {
    let RevisionPair {
        prior,
        superseding,
        packages,
        dependencies,
        cases,
    } = pair;
    if prior.identity != superseding.identity {
        return Err(PairDefect::IdentityMismatch {
            prior_authority: prior.identity.authority,
            prior_identity: prior.identity.identity,
            superseding_authority: superseding.identity.authority,
            superseding_identity: superseding.identity.identity,
        });
    }
    if cases.is_empty() {
        return Err(PairDefect::NoCases);
    }
    let prior_reference = reference_of(&prior)?;
    let superseding_reference = reference_of(&superseding)?;
    let packages = fsl_model_intake::package_input(packages.iter().map(Vec::as_slice))
        .map_err(|refusal| PairDefect::Packages(format!("{refusal:?}")))?;
    let dependencies = DependencyInput::new(dependencies)
        .map_err(|error| PairDefect::Dependencies(error.to_string()))?;
    Ok(cases
        .into_iter()
        .enumerate()
        .map(|(index, case)| {
            let name = CaseName {
                prior: prior_reference.clone(),
                superseding: superseding_reference.clone(),
                selection: selection_name(&case.file.selection),
            };
            let (before_request, after_request) = match case_requests(
                index,
                &case,
                &packages,
                &dependencies,
                [&prior, &superseding],
            ) {
                Ok(requests) => requests,
                Err(defect) => {
                    return CaseEntry {
                        name,
                        prior: None,
                        superseding: None,
                        limits: Vec::new(),
                        defect: Some(defect.to_string()),
                        result: CaseResult::ToolFailure,
                    };
                }
            };
            let kind = SelectionKind::of(&before_request.selection);
            let before = observe(before_request);
            let after = observe(after_request);
            let result = compare(
                Side {
                    class: before.classification.class,
                    stage: before.stage,
                },
                Side {
                    class: after.classification.class,
                    stage: after.stage,
                },
                kind,
            );
            let mut limits = limit_reports(SideName::Prior, &before.classification);
            limits.extend(limit_reports(SideName::Superseding, &after.classification));
            CaseEntry {
                name,
                prior: Some(SideReport::new(before.stage, &before.classification)),
                superseding: Some(SideReport::new(after.stage, &after.classification)),
                limits,
                defect: None,
                result,
            }
        })
        .collect())
}

/// The source reference of one provision, read as FR-001 admits it.
fn reference_of(provision: &SourceProvision) -> Result<RawSourceRef, PairDefect> {
    Source::read_typed(
        provision.identity.clone(),
        provision.path.clone(),
        &provision.bytes,
        usize::MAX,
    )
    .map(|source| source.reference().clone())
    .map_err(|refusal| PairDefect::Source {
        path: provision.path.clone(),
        message: refusal.error.message,
    })
}

/// Run one request and classify it. A request that cannot be formed is a
/// tool failure of the case.
fn observe(request: ClauseRunRequest) -> Observed {
    match fsl_replay::spine::run_clause(request) {
        Ok(report) => {
            let run = classify_clause_run(&report);
            Observed {
                stage: run.stage,
                classification: run.classification,
            }
        }
        Err(ClauseRunRefusal::EmptySource) => Observed {
            stage: ClauseRunStage::Compile,
            classification: Classification {
                class: RefinementClass::ToolFailure,
                causes: Vec::new(),
            },
        },
    }
}

/// Read and check one pair. Nothing runs until `pair.json`, both units, the
/// packages and the dependencies are well formed; a case that cannot be
/// formed is a tool failure of that case alone.
fn load_pair(directory: &Path, repository: &Path) -> Result<RevisionPair, PairDefect> {
    let roots = Roots {
        pair: directory
            .canonicalize()
            .map_err(|source| read_error(directory, source))?,
        repository: repository
            .canonicalize()
            .map_err(|source| read_error(repository, source))?,
    };
    let file: PairFile = serde_json::from_slice(&read_in(&roots, PAIR_FILE)?)?;
    if file.prior.authority != file.superseding.authority
        || file.prior.identity != file.superseding.identity
    {
        return Err(PairDefect::IdentityMismatch {
            prior_authority: file.prior.authority,
            prior_identity: file.prior.identity,
            superseding_authority: file.superseding.authority,
            superseding_identity: file.superseding.identity,
        });
    }
    if file.cases.is_empty() {
        return Err(PairDefect::NoCases);
    }
    let prior = provision(&roots, &file.prior)?;
    let superseding = provision(&roots, &file.superseding)?;
    let packages = file
        .packages
        .iter()
        .map(|path| read_in(&roots, path))
        .collect::<Result<Vec<_>, _>>()?;
    let dependencies = dependencies(&roots, &file.dependencies)?;
    let mut documents = Documents::new(&roots);
    let mut cases = Vec::new();
    for (index, case) in file.cases.into_iter().enumerate() {
        let observations = observations_of(index, &case, &mut documents)?;
        cases.push(CaseProvision {
            file: case,
            observations,
        });
    }
    Ok(RevisionPair {
        prior,
        superseding,
        packages,
        dependencies,
        cases,
    })
}

/// The observation documents of one case. A path that is absolute or outside
/// its directory is the pair's defect; any other defect is the case's. A case
/// whose limits are refused reads no document: it is formed no further.
fn observations_of(
    index: usize,
    case: &CaseFile,
    documents: &mut Documents<'_>,
) -> Result<Result<BTreeMap<String, SuppliedObservation>, CaseDefect>, PairDefect> {
    if QualificationCaseLimits::of(case).is_err() {
        return Ok(Ok(BTreeMap::new()));
    }
    let mut observations = BTreeMap::new();
    for (key, path) in &case.observations {
        match documents.read(key, path) {
            Ok(document) => {
                observations.insert(key.clone(), document);
            }
            Err(defect @ (PairDefect::AbsolutePath { .. } | PairDefect::OutsidePair { .. })) => {
                return Err(defect);
            }
            Err(defect) => {
                return Ok(Err(CaseDefect {
                    index,
                    member: format!("observations.{key}"),
                    reason: defect.to_string(),
                }));
            }
        }
    }
    Ok(Ok(observations))
}

/// The requests of one case against both revisions, or the member the case
/// cannot be formed from.
fn case_requests(
    index: usize,
    case: &CaseProvision,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
    revisions: [&SourceProvision; 2],
) -> Result<(ClauseRunRequest, ClauseRunRequest), CaseDefect> {
    let at = |member: &str, reason: String| CaseDefect {
        index,
        member: member.to_owned(),
        reason,
    };
    let limits =
        QualificationCaseLimits::of(&case.file).map_err(|error| at(&error.at, error.reason))?;
    let observations = case.observations.clone()?;
    let build = |revision: &SourceProvision| {
        read_clause_run_request(ClauseRequestParts {
            clocks: Default::default(),
            source: revision.source(),
            package_name: super::layering::package_name_of(&revision.identity),
            packages: packages.clone(),
            dependencies: dependencies.clone(),
            observations: observations.clone(),
            selection: case
                .file
                .selection
                .into_parts()
                .map_err(|error| at(&error.at, error.reason))?,
            limits: limits.spine,
            observation_limits: limits.observation,
            accounting: limits.accounting(),
            ledger: None,
        })
        .map_err(|error| at(&error.at, error.reason))
    };
    let [prior, superseding] = revisions;
    Ok((build(prior)?, build(superseding)?))
}

fn read_error(path: &Path, source: io::Error) -> PairDefect {
    PairDefect::Read {
        path: path.display().to_string(),
        source,
    }
}

/// The bytes of `path`, inside the pair directory or, after the `repo:`
/// prefix, inside the repository. A path that is absolute, or that reaches
/// outside its directory lexically or through a link, is refused.
#[ix_trace_rs::string_edge]
fn read_in(roots: &Roots, path: &str) -> Result<Vec<u8>, PairDefect> {
    let (root, relative) = match path.strip_prefix(REPOSITORY_PREFIX) {
        Some(relative) => (&roots.repository, relative),
        None => (&roots.pair, path),
    };
    let relative_path = Path::new(relative);
    let mut depth = 0_usize;
    for component in relative_path.components() {
        match component {
            Component::Prefix(_) | Component::RootDir => {
                return Err(PairDefect::AbsolutePath {
                    path: path.to_owned(),
                });
            }
            Component::CurDir => {}
            Component::Normal(_) => depth += 1,
            Component::ParentDir => {
                depth = depth
                    .checked_sub(1)
                    .ok_or_else(|| PairDefect::OutsidePair {
                        path: path.to_owned(),
                    })?;
            }
        }
    }
    let resolved = root
        .join(relative_path)
        .canonicalize()
        .map_err(|source| read_error(Path::new(path), source))?;
    if !resolved.starts_with(root) {
        return Err(PairDefect::OutsidePair {
            path: path.to_owned(),
        });
    }
    fs::read(&resolved).map_err(|source| read_error(Path::new(path), source))
}

fn provision(roots: &Roots, file: &SourceFile) -> Result<SourceProvision, PairDefect> {
    Ok(SourceProvision {
        identity: SourceIdentity::new(file.authority.clone(), file.identity.clone()),
        path: file.path.clone(),
        bytes: read_in(roots, &file.path)?,
    })
}

fn dependencies(
    roots: &Roots,
    files: &[DependencyFile],
) -> Result<Vec<SuppliedLibrary>, PairDefect> {
    files
        .iter()
        .map(|file| {
            Ok(SuppliedLibrary {
                identity: file.library.clone(),
                source: SourceIdentity::new(file.authority.clone(), file.identity.clone()),
                path: file.path.clone(),
                bytes: read_in(roots, &file.path)?,
            })
        })
        .collect()
}

/// The limit sets one case states, each resolved against the setting table.
struct QualificationCaseLimits {
    spine: SpineLimits,
    observation: ObservationLimits,
    accounting: Vec<(AccountingSetting, u64)>,
}

impl QualificationCaseLimits {
    /// Resolve the four limit sets of `case`; a set the case does not state
    /// keeps its published default. Refuses with the member at fault.
    fn of(case: &CaseFile) -> Result<Self, LocatedReason> {
        let refused = |member: &str, reason: String| LocatedReason::new(member, reason);
        let mut spine = SpineLimits::default();
        for (name, bound) in &case.limits {
            let setting = Setting::from_name(name)
                .ok_or_else(|| refused("limits", format!("{name} is not a setting")))?;
            if !spine.set_bound(setting, *bound) {
                return Err(refused("limits", format!("{name} is not a spine limit")));
            }
        }
        for (name, bound) in &case.model_limits {
            let setting = Setting::from_name(name)
                .ok_or_else(|| refused("model_limits", format!("{name} is not a setting")))?;
            if !spine.model.set_bound(setting, *bound) {
                return Err(refused(
                    "model_limits",
                    format!("{name} is not a model limit"),
                ));
            }
        }
        let observation = ObservationLimitsWire::resolve(case.observation_limits.as_ref())
            .map_err(|error| refused("observation_limits", error.reason))?;
        let mut value = fsl_replay_base::limits::default_value_limits();
        let accounting = case
            .accounting
            .iter()
            .map(
                |(name, bound)| match AccountingSetting::from_counter(name) {
                    Some(setting) if value.set_bound(setting, *bound) => Ok((setting, *bound)),
                    Some(_) => Err(refused("accounting", format!("{name} bounds no value"))),
                    None => Err(refused("accounting", format!("{name} is not a counter"))),
                },
            )
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            spine,
            observation,
            accounting,
        })
    }

    fn accounting(&self) -> filament_exact::ValueLimits {
        let mut limits = fsl_replay_base::limits::default_value_limits();
        for (setting, bound) in &self.accounting {
            limits.set_bound(*setting, *bound);
        }
        limits
    }
}

/// The observation documents of one pair, each read once.
struct Documents<'a> {
    roots: &'a Roots,
    read: BTreeMap<String, SuppliedObservation>,
}

impl<'a> Documents<'a> {
    fn new(roots: &'a Roots) -> Self {
        Self {
            roots,
            read: BTreeMap::new(),
        }
    }

    /// The document at `path`, read for the observation `key`.
    fn read(&mut self, key: &str, path: &str) -> Result<SuppliedObservation, PairDefect> {
        if let Some(held) = self.read.get(path) {
            return Ok(held.clone());
        }
        let bytes = read_in(self.roots, path)?;
        let document =
            SuppliedObservation::from_document(key, bytes).map_err(|error| PairDefect::Source {
                path: path.to_owned(),
                message: error.to_string(),
            })?;
        self.read.insert(path.to_owned(), document.clone());
        Ok(document)
    }
}

/// The name of a case's selection: everything that distinguishes it from
/// another case over the same documents.
fn selection_name(selection: &ClauseRunSelectionWire) -> SelectionName {
    if let Some(clause) = &selection.clause {
        return SelectionName::Clause {
            name: clause.name.clone(),
            observation: clause.observation.clone(),
            self_object: clause.self_object.as_ref().map(|object| ObjectName {
                population: object.population.clone(),
                key: object.key.clone(),
            }),
            anchor: clause.anchor.as_ref().map(|anchor| match anchor {
                AnchorWire::Initialization { name } => AnchorName::Initialization(name.clone()),
                AnchorWire::Handler { name } => AnchorName::Handler(name.clone()),
            }),
            parameters: clause
                .parameters
                .iter()
                .flatten()
                .map(|(name, value)| (name.clone(), value.get().to_owned()))
                .collect(),
        };
    }
    if let Some(frame) = &selection.frame {
        return SelectionName::Frame {
            operation: frame.operation.clone(),
            invocation: frame.invocation.clone(),
        };
    }
    if let Some(function) = &selection.function {
        return SelectionName::Function {
            name: function.name.clone(),
            snapshot: function.snapshot.clone(),
            arguments: function
                .arguments
                .iter()
                .map(|argument| ArgumentName {
                    parameter: argument.parameter.clone(),
                    value: argument.value.get().to_owned(),
                })
                .collect(),
        };
    }
    SelectionName::Unselected
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    const SNAPSHOT: &str = r#"{"format":"filament.state.snapshot/v1","identity":{"authority":"agent-ix","identity":"inputs/snapshot.json"},"observation":"current","anchor":{"kind":"handler","name":"validate"},"populations":[]}"#;

    fn unit(comparison: &str) -> Vec<u8> {
        format!(
            "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction test using v(x: Integer): Boolean pure {{ x {comparison} 0 }}\n"
        )
        .into_bytes()
    }

    fn source(path: &str, bytes: Vec<u8>) -> SourceProvision {
        SourceProvision {
            identity: SourceIdentity::new("agent-ix".to_owned(), "example/compat".to_owned()),
            path: path.to_owned(),
            bytes,
        }
    }

    /// A `test(x)` function case over the empty snapshot.
    fn case(argument: i64) -> CaseProvision {
        let file: CaseFile = serde_json::from_value(json!({
            "selection": {"function": {
                "name": "test",
                "arguments": [{"parameter": "x", "value": {"integer": argument.to_string()}}],
                "snapshot": "empty",
            }},
            "observations": {"empty": "inputs/snapshot.json"},
        }))
        .unwrap();
        let document =
            SuppliedObservation::from_document("empty", SNAPSHOT.as_bytes().to_vec()).unwrap();
        CaseProvision {
            file,
            observations: Ok(BTreeMap::from([("empty".to_owned(), document)])),
        }
    }

    fn pair(prior: &str, superseding: &str, arguments: &[i64]) -> RevisionPair {
        RevisionPair {
            prior: source("inputs/prior.native", unit(prior)),
            superseding: source("inputs/superseding.native", unit(superseding)),
            packages: Vec::new(),
            dependencies: Vec::new(),
            cases: arguments.iter().map(|argument| case(*argument)).collect(),
        }
    }

    fn report_of(pair: RevisionPair) -> Value {
        let entries = compare_pair(pair).expect("the pair is well formed");
        let text = Report::new(Vec::new(), Vec::new(), entries)
            .to_json()
            .unwrap();
        serde_json::from_str(&text).unwrap()
    }

    /// V1-TOOL-011, FSpec FR-452-AC-1, FR-343-AC-1: given the two source
    /// provisions of `example/compat` in memory, the unchanged function holds,
    /// the verdict is success with exit 0, and the report ends with its
    /// scope; no file is read.
    #[trace("FSpec-FR-452-AC-1", "FR-343-AC-1", "FR-344-AC-8")]
    #[test]
    fn two_in_memory_provisions_of_one_unit_hold() {
        let report = report_of(pair(">=", ">=", &[0]));
        assert_eq!(report["exit"], 0, "{report}");
        assert_eq!(report["cases"][0]["result"], "holds", "{report}");
        assert_eq!(report["scope"], "listed-cases", "{report}");
    }

    /// FSpec FR-452-AC-1, FR-343-AC-2: the same provisions with the
    /// superseding `>` regress argument 0, name that case, and hold argument 1;
    /// the verdict is violation, exit 10.
    #[trace("FSpec-FR-452-AC-1", "FR-343-AC-2")]
    #[test]
    fn a_tightened_superseding_provision_regresses_exactly_the_changed_argument() {
        let report = report_of(pair(">=", ">", &[0, 1]));
        assert_eq!(report["exit"], 10, "{report}");
        let results: Vec<_> = report["cases"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| entry["result"].as_str().unwrap().to_owned())
            .collect();
        assert_eq!(results, ["regression", "holds"], "{report}");
    }

    /// FSpec FR-452-AC-5: provisions of two units are a defect of the pair, and
    /// a pair with no case is one too.
    #[trace("FSpec-FR-452-AC-5")]
    #[test]
    fn provisions_of_two_units_or_no_case_are_the_pairs_defect() {
        let mut other = pair(">=", ">=", &[0]);
        other.superseding.identity =
            SourceIdentity::new("agent-ix".to_owned(), "example/other".to_owned());
        assert!(matches!(
            compare_pair(other),
            Err(PairDefect::IdentityMismatch { .. })
        ));
        assert!(matches!(
            compare_pair(pair(">=", ">=", &[])),
            Err(PairDefect::NoCases)
        ));
    }
}
