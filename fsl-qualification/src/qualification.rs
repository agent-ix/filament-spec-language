// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-350..FR-353: execute the FSpec complete-V1 corpus against FSL and
//! settle/report capability qualification.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs;
use std::path::{Component, Path, PathBuf};

use fsl_foundation::diagnostic::Code;
use fsl_foundation::unique_json::{self, Deep};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::error::{Error, Result};
use crate::Outcome;

mod adapters;

pub(crate) fn admits_monitor_batch(
    root: &Path,
    input: &Input,
) -> std::result::Result<bool, crate::UnbuildableCause> {
    adapters::admits_monitor_batch(root, input)
}
pub mod runtime_i11;
#[cfg(feature = "test-support")]
pub mod runtime_owner_test_fixture;
#[cfg(test)]
mod scoped_parity_tests;
#[cfg(feature = "test-support")]
pub mod specialized_test_fixture;

const USAGE: &str = "usage: cargo xtask qualify [--corpus <dir>] [--capability <id>]... [--limit <setting>=<value>]... [--text]";
const CORPUS_FILE: &str = "complete-v1.json";
const PUBLISHED_CORPUS_DIRECTORY: &str = "proposals/conformance-corpus-v1/fixtures";
const SCHEMA_FILE: &str = "proposals/conformance-corpus-v1/schema.json";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum QualificationOption {
    Text,
    Corpus,
    Capability,
    Limit,
}

impl QualificationOption {
    fn parse(value: &str) -> Option<Self> {
        match value.as_bytes() {
            b"--text" => Some(Self::Text),
            b"--corpus" => Some(Self::Corpus),
            b"--capability" => Some(Self::Capability),
            b"--limit" => Some(Self::Limit),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "kebab-case")]
enum CorpusVersion {
    #[serde(rename = "filament.conformance-corpus/v1")]
    CompleteV1,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "kebab-case")]
#[doc(hidden)]
pub enum InputKind {
    Source,
    Model,
    Input,
    Call,
    ObjectContext,
    Population,
    ReplayRequest,
    Bytes,
}

/// The corpus's declared consumer scope, shared with its operation-owner host.
#[derive(Clone, Copy, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum ConsumerType {
    /// Language conformance.
    Language,
    /// Runtime conformance.
    Runtime,
    /// Tool conformance.
    Tool,
    /// Monitor conformance.
    Monitor,
    /// Analyzer or backend conformance.
    #[serde(rename = "analyzer/backend")]
    AnalyzerBackend,
    /// Consuming-system conformance.
    #[serde(rename = "consuming-system")]
    ConsumingSystem,
}

/// The corpus's existing operation selection, including unrecognized names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Operation {
    /// Compile a source unit.
    Compile,
    /// Execute a runtime request.
    Run,
    /// Analyze a native request.
    Analyze,
    /// Replay retained evidence.
    Replay,
    /// Format a source unit.
    Format,
    /// An operation outside the runner's recognized dispatch set.
    Other(String),
}

impl Operation {
    /// The original corpus spelling used by serialization and owner lookup.
    #[implements("FR-350-AC-27")]
    pub fn as_str(&self) -> &str {
        match self {
            Self::Compile => "compile",
            Self::Run => "run",
            Self::Analyze => "analyze",
            Self::Replay => "replay",
            Self::Format => "format",
            Self::Other(operation) => operation,
        }
    }
}

impl<'de> Deserialize<'de> for Operation {
    /// Decode the corpus's open operation name once; dispatch uses Operation.
    #[implements("FR-350-AC-27")]
    #[ix_trace_rs::string_edge]
    fn deserialize<D: serde::Deserializer<'de>>(
        deserializer: D,
    ) -> std::result::Result<Self, D::Error> {
        Ok(match String::deserialize(deserializer)?.as_str() {
            "compile" => Self::Compile,
            "run" => Self::Run,
            "analyze" => Self::Analyze,
            "replay" => Self::Replay,
            "format" => Self::Format,
            operation => Self::Other(operation.to_owned()),
        })
    }
}

impl Serialize for Operation {
    #[implements("FR-350-AC-27")]
    fn serialize<S: serde::Serializer>(
        &self,
        serializer: S,
    ) -> std::result::Result<S::Ok, S::Error> {
        serializer.serialize_str(self.as_str())
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct Corpus {
    contract_version: CorpusVersion,
    pub vectors: Vec<Vector>,
    results: Vec<CorpusResult>,
    coverage: Coverage,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Coverage {
    primary: Vec<Capability>,
    criteria_rollups: Vec<CriterionRollup>,
    consumer_rollups: Vec<ConsumerRollup>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct CorpusResult {
    #[allow(dead_code)]
    subject: Subject,
    #[allow(dead_code)]
    run_id: String,
    vector_id: String,
    #[allow(dead_code)]
    outcome: String,
    #[allow(dead_code)]
    artifacts: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct CriterionRollup {
    criterion_id: String,
    capability_ids: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct ConsumerRollup {
    consumer_type: ConsumerType,
    capability_ids: Vec<String>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Capability {
    capability_id: String,
    applicability: CapabilityApplicability,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct CapabilityApplicability {
    consumer_types: Vec<ConsumerType>,
    semantic_profiles: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct Vector {
    pub id: String,
    pub capability_id: String,
    class: String,
    mutation_of: Option<String>,
    subject: Subject,
    pub applicability: VectorApplicability,
    pub input: Input,
    expected: Expected,
}

/// The admitted corpus subject borrowed by its operation-owner classifier.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Subject {
    consumer_type: ConsumerType,
    operation: Operation,
}

impl Subject {
    /// The consumer scope retained from the corpus subject.
    #[implements("FR-350-AC-27")]
    pub fn consumer_type(&self) -> ConsumerType {
        self.consumer_type
    }

    /// The operation retained from the corpus subject.
    #[implements("FR-350-AC-27")]
    pub fn operation(&self) -> &Operation {
        &self.operation
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct VectorApplicability {
    pub consumer_types: Vec<ConsumerType>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct Input {
    pub files: Vec<InputFile>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct InputFile {
    pub kind: InputKind,
    pub path: String,
}

/// The corpus's existing independently authored value or refusal disposition.
/// Classification borrows this representation without a host-specific wire.
#[derive(Clone, Debug, Serialize)]
#[serde(tag = "disposition", rename_all = "snake_case")]
pub enum Expected {
    /// The complete value returned by the selected operation.
    Value {
        /// The authored JSON value retained without projection.
        value: Deep,
    },
    /// A catalog refusal and its operation-defined comparison details.
    Refusal {
        /// The exact operation-owner catalog code.
        code: String,
        /// The exact operation-owner cause.
        cause: String,
        /// The authored operation-defined detail selectors.
        details: Deep,
    },
}

impl<'de> Deserialize<'de> for Expected {
    fn deserialize<D: serde::Deserializer<'de>>(
        deserializer: D,
    ) -> std::result::Result<Self, D::Error> {
        struct Visitor;
        impl<'de> serde::de::Visitor<'de> for Visitor {
            type Value = Expected;

            fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                formatter.write_str("a closed expected disposition")
            }

            /// Read closed corpus disposition/member spellings into Expected;
            /// code/cause values remain independent oracle data, not classifications.
            #[ix_trace_rs::string_edge]
            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                mut map: A,
            ) -> std::result::Result<Self::Value, A::Error> {
                let mut disposition = None;
                let mut value = None;
                let mut code = None;
                let mut cause = None;
                let mut details = None;
                while let Some(key) = map.next_key::<String>()? {
                    match key.as_str() {
                        "disposition" if disposition.is_none() => {
                            disposition = Some(map.next_value::<String>()?)
                        }
                        "value" if value.is_none() => value = Some(map.next_value::<Deep>()?),
                        "code" if code.is_none() => code = Some(map.next_value::<String>()?),
                        "cause" if cause.is_none() => cause = Some(map.next_value::<String>()?),
                        "details" if details.is_none() => {
                            let value = map.next_value::<Deep>()?;
                            if !value.is_object() {
                                return Err(serde::de::Error::custom(
                                    "refusal details is an object",
                                ));
                            }
                            details = Some(value);
                        }
                        "disposition" | "value" | "code" | "cause" | "details" => {
                            return Err(serde::de::Error::custom(
                                "duplicate expected-disposition member",
                            ))
                        }
                        _ => {
                            return Err(serde::de::Error::unknown_field(
                                &key,
                                &["disposition", "value", "code", "cause", "details"],
                            ))
                        }
                    }
                }
                match disposition.as_deref() {
                    Some("value") if code.is_none() && cause.is_none() && details.is_none() => {
                        Ok(Expected::Value {
                            value: value.ok_or_else(|| serde::de::Error::missing_field("value"))?,
                        })
                    }
                    Some("refusal") if value.is_none() => Ok(Expected::Refusal {
                        code: code.ok_or_else(|| serde::de::Error::missing_field("code"))?,
                        cause: cause.ok_or_else(|| serde::de::Error::missing_field("cause"))?,
                        details: details.unwrap_or_else(|| Deep::new(serde_json::json!({}))),
                    }),
                    None => Err(serde::de::Error::missing_field("disposition")),
                    _ => Err(serde::de::Error::custom(
                        "invalid expected disposition members",
                    )),
                }
            }
        }
        deserializer.deserialize_map(Visitor)
    }
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
enum VectorOutcome {
    Passed,
    Failed,
    ToolFailure,
    Unsupported,
    Incomplete,
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
enum CapabilityOutcome {
    Passed,
    Failed,
    ToolFailure,
    Unsupported,
    Incomplete,
    Uncovered,
}

#[derive(Debug, Serialize)]
struct VectorReport {
    id: String,
    outcome: VectorOutcome,
    expected: Expected,
    actual: Deep,
}

#[derive(Debug, Serialize)]
struct CapabilityReport {
    capability_id: String,
    outcome: CapabilityOutcome,
    deciding_vector_ids: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    gaps: Vec<RequiredVectorGap>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    vectors: Vec<VectorReport>,
    vector_counts: BTreeMap<String, ClassVectorCounts>,
}

/// FSpec-FR-311-AC-5 / FSpec-FR-336-AC-18 / FR-350-AC-48: a required vector class the capability lacks.
#[derive(Debug, Serialize)]
struct RequiredVectorGap {
    capability: String,
    class: &'static str,
    code: &'static str,
}

/// The vector classes every `coverage.primary` capability requires.
const REQUIRED_VECTOR_CLASSES: [&str; 2] = ["positive", "refusal"];

#[derive(Debug, Default, Serialize)]
struct ClassVectorCounts {
    selected: usize,
    executed: usize,
    unexecuted: usize,
    outcomes: VectorOutcomeCounts,
}

#[derive(Debug, Default, Serialize)]
struct VectorOutcomeCounts {
    passed: usize,
    failed: usize,
    unsupported: usize,
    incomplete: usize,
    #[serde(rename = "tool-failure")]
    tool_failure: usize,
}

impl ClassVectorCounts {
    #[implements("FR-352-AC-4", "FR-352-AC-6")]
    fn record(&mut self, outcome: VectorOutcome) {
        self.selected += 1;
        match outcome {
            VectorOutcome::Passed => {
                self.executed += 1;
                self.outcomes.passed += 1;
            }
            VectorOutcome::Failed => {
                self.executed += 1;
                self.outcomes.failed += 1;
            }
            VectorOutcome::Unsupported => {
                self.executed += 1;
                self.outcomes.unsupported += 1;
            }
            VectorOutcome::Incomplete => {
                self.unexecuted += 1;
                self.outcomes.incomplete += 1;
            }
            VectorOutcome::ToolFailure => {
                self.unexecuted += 1;
                self.outcomes.tool_failure += 1;
            }
        }
    }
}

#[implements("FR-352-AC-4", "FR-352-AC-5")]
fn empty_vector_counts() -> BTreeMap<String, ClassVectorCounts> {
    [
        "positive",
        "lower-boundary",
        "upper-boundary",
        "just-outside",
        "refusal",
        "incomplete",
        "metamorphic",
    ]
    .into_iter()
    .map(|class| (class.to_owned(), ClassVectorCounts::default()))
    .collect()
}

#[derive(Debug, Serialize)]
struct Counts {
    passed: usize,
    failed: usize,
    #[serde(rename = "tool-failure")]
    tool_failure: usize,
    unsupported: usize,
    incomplete: usize,
    uncovered: usize,
}

#[derive(Debug, Serialize)]
struct CoverageReport {
    passed: usize,
    in_scope: usize,
    percent: f64,
}

#[derive(Debug, Serialize)]
struct Report {
    fsl_version: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    qualification: Option<&'static str>,
    scope: Vec<String>,
    verdict: &'static str,
    #[serde(skip)]
    default_scope: bool,
    counts: Counts,
    coverage: CoverageReport,
    capabilities: Vec<CapabilityReport>,
    /// Every inventory capability with its executed vector counts.
    inventory: Vec<InventoryRow>,
    /// FR-567: the parts the verdict covers, in the order they ran.
    parts: Vec<crate::qualify::PartReport>,
}

/// A qualification report and the exact public-operation bytes of its passed
/// vectors. Operation bytes are deliberately separate from the FR-352 report.
pub struct Execution {
    /// The command's report and exit status.
    pub outcome: Outcome,
    /// Passed vector ids in bytewise order, paired with their operation bytes.
    pub outputs: BTreeMap<String, Vec<u8>>,
}

/// Execute against an explicitly selected FSpec checkout, without changing
/// process-global environment variables.
pub fn execute_with_fspec(fspec: &Path, operands: &[OsString]) -> Result<Execution> {
    execute_with_parts(fspec, operands, None)
}

/// One schema refusal of the corpus preflight: the refused instance, the
/// schema keyword and, for a missing required member, its name. The CLI
/// message and the `qualify-corpus` adapter both read this type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SchemaReason {
    /// JSON pointer of the refused instance (the object lacking a member).
    pub(crate) instance: String,
    /// The schema keyword that refused it, such as `required`.
    pub(crate) keyword: String,
    /// The missing required member, when the keyword is `required`.
    pub(crate) missing: Option<String>,
    schema_path: String,
}

impl std::fmt::Display for SchemaReason {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut pointer = self.instance.clone();
        if let Some(member) = &self.missing {
            pointer.push('/');
            pointer.push_str(&member.replace('~', "~0").replace('/', "~1"));
        }
        write!(formatter, "{pointer}: fails schema {}", self.schema_path)
    }
}

/// Why the corpus bytes are not admitted by the FR-336 preflight.
#[derive(Debug)]
pub(crate) enum Refusal {
    /// The bytes are not unique-member JSON or cannot be canonicalized.
    Unreadable(String),
    /// The bytes are valid JSON but not in canonical encoding.
    NotCanonical,
    /// The schema refuses the document, in the validator's order.
    Schema(Vec<SchemaReason>),
}

/// The unique-member, canonical-encoding and schema checks of the preflight.
pub(crate) fn admit_bytes(
    schema: &jsonschema::JSONSchema,
    bytes: &[u8],
) -> std::result::Result<Deep, Refusal> {
    let value = unique_json::read(bytes).map_err(|error| Refusal::Unreadable(error.to_string()))?;
    let document = filament_canonical::read(bytes, u64::try_from(bytes.len()).unwrap_or(u64::MAX))
        .map_err(|error| Refusal::Unreadable(format!("canonicalize: {error}")))?;
    let canonical =
        filament_canonical::to_vec(&document, filament_canonical::Limits::new(u64::MAX))
            .map_err(|error| Refusal::Unreadable(format!("canonicalize: {error}")))?;
    if canonical != bytes {
        return Err(Refusal::NotCanonical);
    }
    if let Err(errors) = schema.validate(&value) {
        return Err(Refusal::Schema(
            errors
                .map(|error| {
                    let schema_path = error.schema_path.to_string();
                    let keyword = schema_path
                        .rsplit('/')
                        .next()
                        .unwrap_or_default()
                        .to_owned();
                    let missing = match &error.kind {
                        jsonschema::error::ValidationErrorKind::Required { property } => {
                            property.as_str().map(str::to_owned)
                        }
                        _ => None,
                    };
                    SchemaReason {
                        instance: error.instance_path.to_string(),
                        keyword,
                        missing,
                        schema_path,
                    }
                })
                .collect(),
        ));
    }
    Ok(value)
}

/// Whether the decoded corpus fails the preflight's semantic checks.
pub(crate) fn semantic_refusal(bytes: &[u8]) -> bool {
    serde_json::from_slice::<Corpus>(bytes)
        .map_or(true, |corpus| validate_semantics(&corpus).is_err())
}

/// The compiled FR-336 corpus schema of an FSpec checkout.
pub(crate) fn corpus_schema(fspec: &Path) -> Result<jsonschema::JSONSchema> {
    let schema_path = fspec.join(SCHEMA_FILE);
    let schema_bytes = fs::read(&schema_path).map_err(|error| {
        Error::QualificationRefusal(format!("{}: {error}", schema_path.display()))
    })?;
    let schema: Value = serde_json::from_slice(&schema_bytes).map_err(|error| {
        Error::QualificationRefusal(format!(
            "{}: invalid schema JSON: {error}",
            schema_path.display()
        ))
    })?;
    jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .map_err(|error| Error::QualificationRefusal(format!("invalid FR-336 schema: {error}")))
}

/// Shared corpus, schema, scope and settings preflight. No vector executes here.
#[implements("FR-353-AC-5")]
#[doc(hidden)]
pub fn prepare(fspec: &Path, operands: &[OsString]) -> Result<PreparedCorpus> {
    let args = parse_args(operands)?;
    let limits = fsl_replay::CallerLimits::from_operands(args.limits.iter().map(String::as_str))
        .map_err(|error| Error::QualificationRefusal(error.to_string()))?;
    // No `--corpus`: the corpus the standard publishes, from the same pinned
    // FSpec view as the schema.
    let corpus_path = args
        .corpus
        .clone()
        .unwrap_or_else(|| fspec.join(PUBLISHED_CORPUS_DIRECTORY));
    let corpus_root = fs::canonicalize(&corpus_path).map_err(|error| {
        Error::QualificationRefusal(format!("{}: {error}", corpus_path.display()))
    })?;
    if !corpus_root.is_dir() {
        return Err(Error::QualificationRefusal(format!(
            "{} is not a corpus directory",
            corpus_root.display()
        )));
    }
    let schema_path = fspec.join(SCHEMA_FILE);
    let schema_bytes = fs::read(&schema_path).map_err(|error| {
        Error::QualificationRefusal(format!("{}: {error}", schema_path.display()))
    })?;
    let schema: Value = serde_json::from_slice(&schema_bytes).map_err(|error| {
        Error::QualificationRefusal(format!(
            "{}: invalid schema JSON: {error}",
            schema_path.display()
        ))
    })?;
    let adapters = adapters::Schemas::new(fspec, &schema)?;
    let schema = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .map_err(|error| Error::QualificationRefusal(format!("invalid FR-336 schema: {error}")))?;
    let corpus_path = corpus_root.join(CORPUS_FILE);
    let corpus_bytes = fs::read(&corpus_path).map_err(|error| {
        Error::QualificationRefusal(format!("{}: {error}", corpus_path.display()))
    })?;
    let value = admit_bytes(&schema, &corpus_bytes).map_err(|refusal| {
        Error::QualificationRefusal(match refusal {
            Refusal::Unreadable(reason) => format!("{}: {reason}", corpus_path.display()),
            Refusal::NotCanonical => format!("{} is not canonical JSON", corpus_path.display()),
            Refusal::Schema(reasons) => reasons
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("; "),
        })
    })?;
    // Fixed-shape corpus fields decode directly from the bytes. Expected
    // payloads use RawValue below, so serde never builds an internally-tagged
    // recursive Content tree for an arbitrary operation oracle.
    let corpus: Corpus = serde_json::from_slice(&corpus_bytes).map_err(|error| {
        Error::QualificationRefusal(format!("{}: {error}", corpus_path.display()))
    })?;
    drop(value);
    validate_semantics(&corpus)?;

    let all_capabilities = corpus
        .coverage
        .primary
        .iter()
        .map(|cap| (cap.capability_id.as_str(), cap))
        .collect::<BTreeMap<_, _>>();
    let default_scope = args.capabilities.is_empty();
    let profiles = fsl_profiles();
    let mut scope = if default_scope {
        corpus
            .coverage
            .primary
            .iter()
            .filter(|cap| {
                cap.applicability
                    .consumer_types
                    .iter()
                    .any(|kind| fsl_consumer(*kind))
                    && cap
                        .applicability
                        .semantic_profiles
                        .iter()
                        .any(|profile| profiles.contains(profile))
            })
            .collect::<Vec<_>>()
    } else {
        let ids = args.capabilities.iter().cloned().collect::<BTreeSet<_>>();
        ids.into_iter()
            .map(|id| {
                all_capabilities.get(id.as_str()).copied().ok_or_else(|| {
                    Error::QualificationRefusal(format!(
                        "unknown_required_feature/unknown-feature: unknown capability id {id}"
                    ))
                })
            })
            .collect::<Result<Vec<_>>>()?
    };
    if scope.is_empty() {
        return Err(Error::QualificationScopeRefusal {
            cause: crate::error::QualificationCause::EmptyScope,
            locus: crate::error::QualificationLocus::ResolvedScope,
        });
    }
    scope.sort_by(|left, right| left.capability_id.cmp(&right.capability_id));
    let scope_ids = scope
        .iter()
        .map(|cap| cap.capability_id.clone())
        .collect::<Vec<_>>();
    Ok(PreparedCorpus {
        args,
        limits,
        corpus_root,
        adapters,
        corpus,
        scope_ids,
        default_scope,
    })
}

#[doc(hidden)]
pub struct PreparedCorpus {
    pub args: Args,
    pub limits: fsl_replay::CallerLimits,
    pub corpus_root: PathBuf,
    adapters: adapters::Schemas,
    pub corpus: Corpus,
    pub scope_ids: Vec<String>,
    default_scope: bool,
}

/// Vector identities admitted for every part of one qualification execution.
pub(crate) struct ResolvedSelection {
    vector_ids: BTreeSet<String>,
}

impl ResolvedSelection {
    #[implements("FR-563-AC-21")]
    fn resolve(prepared: &PreparedCorpus) -> Self {
        Self {
            vector_ids: prepared
                .corpus
                .vectors
                .iter()
                .filter(|vector| {
                    prepared.scope_ids.contains(&vector.capability_id)
                        && vector
                            .applicability
                            .consumer_types
                            .contains(&vector.subject.consumer_type)
                        && is_fsl_subject(&vector.subject)
                })
                .map(|vector| vector.id.clone())
                .collect(),
        }
    }

    pub(crate) fn contains(&self, vector_id: &str) -> bool {
        self.vector_ids.contains(vector_id)
    }
}

/// Qualification over the preflight corpus and the selected lifecycle matrix.
pub(crate) fn execute_with_parts(
    fspec: &Path,
    operands: &[OsString],
    matrix: Option<&[crate::MatrixCell]>,
) -> Result<Execution> {
    execute_with_parts_and_parity(fspec, operands, matrix, None)
}

/// Runs the `parity` part over the corpus directory it is given.
pub(crate) type ParityRunner<'a> =
    &'a dyn Fn(&Path, &ResolvedSelection) -> Result<crate::qualify::PartReport>;

/// Execute with an optional test-only parity runner. Production callers pass
/// `None`; test-support substitution does not enter the command-line parser.
#[implements("FR-567-AC-9", "FR-567-AC-10", "FR-353-AC-6")]
#[implements("FR-350-AC-86")]
pub(crate) fn execute_with_parts_and_parity(
    fspec: &Path,
    operands: &[OsString],
    matrix: Option<&[crate::MatrixCell]>,
    parity_runner: Option<ParityRunner<'_>>,
) -> Result<Execution> {
    execute_with_host(
        fspec,
        operands,
        matrix,
        parity_runner,
        None,
        &fsl_replay::Cancel::new(),
    )
}

#[implements(
    "FR-567-AC-9",
    "FR-567-AC-10",
    "FR-353-AC-6",
    "FR-1061-AC-6",
    "FR-352-AC-4",
    "FR-352-AC-5",
    "FR-352-AC-6"
)]
#[implements("FR-563-AC-21")]
#[implements("FR-350-AC-85", "FR-350-AC-86")]
pub(crate) fn execute_with_host(
    fspec: &Path,
    operands: &[OsString],
    matrix: Option<&[crate::MatrixCell]>,
    parity_runner: Option<ParityRunner<'_>>,
    analysis: Option<&dyn crate::qualify::NativeAnalysis>,
    cancel: &fsl_replay::Cancel,
) -> Result<Execution> {
    let prepared = prepare(fspec, operands)?;
    let selection = ResolvedSelection::resolve(&prepared);
    require_analysis_host(&prepared, &selection, analysis)?;
    if prepared.corpus.vectors.iter().any(|vector| {
        selection.contains(&vector.id)
            && adapters::requires_i11_caller(vector, &prepared.corpus_root)
    }) {
        return Err(Error::QualificationHostRefusal {
            cause: crate::error::QualificationCause::MissingI11Caller,
            locus: crate::error::QualificationLocus::I11Caller,
        });
    }
    execute_prepared(
        prepared,
        &selection,
        matrix,
        parity_runner,
        cancel,
        |vector, root, limits, overrides, schemas| {
            execute_vector_with_analysis(vector, root, limits, overrides, schemas, analysis, cancel)
        },
    )
}

#[implements("FR-1061-AC-5", "FR-1061-AC-6")]
#[implements("FR-563-AC-21")]
#[implements("FR-350-AC-85", "FR-350-AC-86")]
pub(crate) fn execute_with_i11_host<C: runtime_i11::NativeI11Caller>(
    fspec: &Path,
    operands: &[OsString],
    matrix: Option<&[crate::MatrixCell]>,
    parity_runner: Option<ParityRunner<'_>>,
    analysis: Option<&dyn crate::qualify::NativeAnalysis>,
    caller: &C,
    cancel: &fsl_replay::Cancel,
) -> Result<Execution> {
    let prepared = prepare(fspec, operands)?;
    let selection = ResolvedSelection::resolve(&prepared);
    require_analysis_host(&prepared, &selection, analysis)?;
    execute_prepared(
        prepared,
        &selection,
        matrix,
        parity_runner,
        cancel,
        |vector, root, limits, overrides, schemas| {
            adapters::execute_i11_with_settlement(vector, root, caller, cancel, |result| {
                settle_execution(vector, result)
            })
            .unwrap_or_else(|| {
                execute_vector_with_analysis(
                    vector, root, limits, overrides, schemas, analysis, cancel,
                )
            })
        },
    )
}

#[implements(
    "FR-567-AC-9",
    "FR-567-AC-10",
    "FR-353-AC-6",
    "FR-350-AC-66",
    "FR-350-AC-67",
    "FR-350-AC-73"
)]
#[implements("FR-563-AC-21")]
fn require_analysis_host(
    prepared: &PreparedCorpus,
    selection: &ResolvedSelection,
    analysis: Option<&dyn crate::qualify::NativeAnalysis>,
) -> Result<()> {
    if analysis.is_none()
        && prepared.corpus.vectors.iter().any(|vector| {
            selection.contains(&vector.id)
                && (vector.subject.operation == Operation::Analyze
                    && matches!(
                        vector.subject.consumer_type,
                        ConsumerType::Runtime | ConsumerType::Tool
                    )
                    || (vector.subject.consumer_type == ConsumerType::Tool
                        && matches!(
                            vector.subject.operation.as_str(),
                            "protocol-analysis"
                                | "recording-analysis"
                                | "protocol-refinement"
                                | "composition-analysis"
                                | "planner-settlement"
                        ))
                    || (vector.subject.consumer_type == ConsumerType::Runtime
                        && vector.subject.operation == Operation::Run
                        && adapters::requires_specialized_host(vector, &prepared.corpus_root)))
        })
    {
        return Err(Error::QualificationHostRefusal {
            cause: crate::error::QualificationCause::MissingAnalysisHost,
            locus: crate::error::QualificationLocus::AnalysisHost,
        });
    }
    Ok(())
}

#[implements(
    "FR-350-AC-7",
    "FR-567-AC-9",
    "FR-567-AC-10",
    "FR-1061-AC-5",
    "FR-352-AC-4",
    "FR-352-AC-5",
    "FR-352-AC-6"
)]
#[implements("FR-563-AC-21")]
#[implements("FR-350-AC-85", "FR-350-AC-86")]
fn execute_prepared(
    prepared: PreparedCorpus,
    selection: &ResolvedSelection,
    matrix: Option<&[crate::MatrixCell]>,
    parity_runner: Option<ParityRunner<'_>>,
    cancel: &fsl_replay::Cancel,
    mut run_vector: impl FnMut(
        &Vector,
        &Path,
        &fsl_replay::CallerLimits,
        &[String],
        &adapters::Schemas,
    ) -> (VectorReport, Option<Vec<u8>>),
) -> Result<Execution> {
    let PreparedCorpus {
        args,
        limits,
        corpus_root,
        adapters,
        corpus,
        scope_ids,
        default_scope,
    } = prepared;
    let scope = corpus
        .coverage
        .primary
        .iter()
        .filter(|cap| scope_ids.contains(&cap.capability_id))
        .collect::<Vec<_>>();
    let mut vector_reports = BTreeMap::<String, Vec<VectorReport>>::new();
    let mut vector_outcomes = BTreeMap::<String, Vec<(String, VectorOutcome)>>::new();
    let mut vector_counts = BTreeMap::<String, BTreeMap<String, ClassVectorCounts>>::new();
    let mut outputs = BTreeMap::new();
    for vector in &corpus.vectors {
        if !selection.contains(&vector.id) {
            continue;
        }
        // Both dispatch boundaries poll, so the handle records that the run
        // saw its cancellation.
        cancel.poll();
        if let Some(cause) = cancel.tripped() {
            return Err(Error::Cancelled(cause));
        }
        let (report, bytes) = run_vector(vector, &corpus_root, &limits, &args.limits, &adapters);
        cancel.poll();
        if let Some(cause) = cancel.tripped() {
            return Err(Error::Cancelled(cause));
        }
        vector_counts
            .entry(vector.capability_id.clone())
            .or_insert_with(empty_vector_counts)
            .get_mut(&vector.class)
            .expect("preflight validates the closed FR-336 vector class")
            .record(report.outcome);
        if report.outcome == VectorOutcome::Passed {
            if let Some(bytes) = bytes {
                outputs.insert(vector.id.clone(), bytes);
            }
        }
        vector_outcomes
            .entry(vector.capability_id.clone())
            .or_default()
            .push((vector.id.clone(), report.outcome));
        vector_reports
            .entry(vector.capability_id.clone())
            .or_default()
            .push(report);
    }
    let mut capability_reports = Vec::new();
    for cap in &scope {
        let outcomes = vector_outcomes
            .remove(&cap.capability_id)
            .unwrap_or_default();
        let mut outcome = settle(&outcomes);
        let class_counts = vector_counts
            .remove(&cap.capability_id)
            .unwrap_or_else(empty_vector_counts);
        let gaps = required_vector_gaps(&corpus.vectors, &cap.capability_id);
        if !gaps.is_empty() && outcome == CapabilityOutcome::Passed {
            outcome = CapabilityOutcome::Incomplete;
        }
        let deciding_vector_ids =
            if outcome == CapabilityOutcome::Passed || outcome == CapabilityOutcome::Uncovered {
                Vec::new()
            } else {
                outcomes
                    .iter()
                    .filter(|(_, vector_outcome)| matches_outcome(outcome, *vector_outcome))
                    .map(|(id, _)| id.clone())
                    .collect()
            };
        let mut details = vector_reports
            .remove(&cap.capability_id)
            .unwrap_or_default();
        details.sort_by(|left, right| left.id.cmp(&right.id));
        details.retain(|detail| detail.outcome != VectorOutcome::Passed);
        capability_reports.push(CapabilityReport {
            capability_id: cap.capability_id.clone(),
            outcome,
            deciding_vector_ids,
            gaps,
            vectors: details,
            vector_counts: class_counts,
        });
    }
    capability_reports.sort_by(|left, right| left.capability_id.cmp(&right.capability_id));
    let counts = count_outcomes(&capability_reports);
    let inventory = inventory_rows(
        filament_specification::V1_CAPABILITIES,
        &corpus.coverage.primary,
        &capability_reports,
    );
    let corpus_failures: Vec<String> = capability_reports
        .iter()
        .filter(|capability| capability.outcome != CapabilityOutcome::Passed)
        .map(|capability| capability.capability_id.clone())
        .collect();
    let mut parts = vec![crate::qualify::PartReport {
        part: "corpus",
        result: if counts.passed == scope_ids.len() {
            crate::qualify::PartResult::Passed
        } else {
            crate::qualify::PartResult::Failed
        },
        failures: corpus_failures,
    }];
    parts.push(crate::qualify::lifecycle_part(matrix));
    parts.push(if let Some(runner) = parity_runner {
        runner(&corpus_root, selection)?
    } else {
        crate::qualify::parity_part(&corpus_root, selection)?
    });
    let qualified = parts.iter().all(crate::qualify::PartReport::passed);
    let report = Report {
        fsl_version: crate::VERSION,
        qualification: default_scope.then_some("complete-v1"),
        scope: scope_ids.clone(),
        verdict: if qualified {
            "qualified"
        } else {
            "not-qualified"
        },
        default_scope,
        coverage: CoverageReport {
            passed: counts.passed,
            in_scope: scope_ids.len(),
            percent: (counts.passed as f64 * 100.0) / scope_ids.len() as f64,
        },
        counts,
        inventory,
        capabilities: capability_reports,
        parts,
    };
    let stdout = if args.text {
        render_text(&report)
    } else {
        serde_json::to_string(&report).map_err(|error| {
            Error::QualificationRefusal(format!("cannot encode report: {error}"))
        })? + "\n"
    };
    Ok(Execution {
        outcome: Outcome {
            stdout,
            code: if qualified { 0 } else { 1 },
        },
        outputs,
    })
}

#[doc(hidden)]
pub struct Args {
    corpus: Option<PathBuf>,
    capabilities: Vec<String>,
    pub limits: Vec<String>,
    pub text: bool,
}

/// Translate a compiler front-end refusal through the corpus adapter used by
/// the repository's backend-agreement command.
#[doc(hidden)]
pub fn gate_front_end_failure(
    failure: fsl_replay::spine::FrontEndFailure,
) -> std::result::Result<serde_json::Value, serde_json::Value> {
    adapters::front_end_failure(failure)
        .map(|execution| execution.actual.into_inner())
        .map_err(|error| serde_json::to_value(error).unwrap_or(serde_json::Value::Null))
}

fn parse_args(operands: &[OsString]) -> Result<Args> {
    let mut corpus = None;
    let mut capabilities = Vec::new();
    let mut limits = Vec::new();
    let mut text = false;
    let mut index = 0;
    while index < operands.len() {
        let option = operands[index].to_str().ok_or(Error::Usage(USAGE))?;
        match QualificationOption::parse(option) {
            Some(QualificationOption::Text) if !text => text = true,
            Some(QualificationOption::Corpus) if corpus.is_none() => {
                index += 1;
                let value = operands.get(index).ok_or(Error::Usage(USAGE))?;
                corpus = Some(PathBuf::from(value));
            }
            Some(QualificationOption::Capability) => {
                index += 1;
                capabilities.push(
                    operands
                        .get(index)
                        .and_then(|value| value.to_str())
                        .ok_or(Error::Usage(USAGE))?
                        .to_owned(),
                );
            }
            Some(QualificationOption::Limit) => {
                index += 1;
                limits.push(
                    operands
                        .get(index)
                        .and_then(|value| value.to_str())
                        .ok_or(Error::Usage(USAGE))?
                        .to_owned(),
                );
            }
            _ => return Err(Error::Usage(USAGE)),
        }
        index += 1;
    }
    Ok(Args {
        corpus,
        capabilities,
        limits,
        text,
    })
}

#[cfg(test)]
fn fspec_dir() -> tempfile::TempDir {
    crate::test_support::published_files_dir("proposals/")
}

#[cfg(test)]
fn execute(operands: &[OsString]) -> Result<Execution> {
    let fspec = fspec_dir();
    execute_with_fspec(fspec.path(), operands)
}

fn validate_semantics(corpus: &Corpus) -> Result<()> {
    if corpus.contract_version != CorpusVersion::CompleteV1 {
        return Err(Error::QualificationRefusal(
            "/contract_version: expected filament.conformance-corpus/v1".to_owned(),
        ));
    }
    let mut capabilities = BTreeSet::new();
    for capability in &corpus.coverage.primary {
        if !capabilities.insert(&capability.capability_id) {
            return Err(Error::QualificationRefusal(format!(
                "duplicate primary capability id {}",
                capability.capability_id
            )));
        }
    }
    let mut ids = BTreeSet::new();
    for vector in &corpus.vectors {
        if !ids.insert(&vector.id) {
            return Err(Error::QualificationRefusal(format!(
                "duplicate vector id {}",
                vector.id
            )));
        }
        if !capabilities.contains(&vector.capability_id) {
            return Err(Error::QualificationRefusal(format!(
                "vector {} references unknown capability {}",
                vector.id, vector.capability_id
            )));
        }
        for file in &vector.input.files {
            let path = Path::new(&file.path);
            if path.is_absolute()
                || path
                    .components()
                    .any(|component| !matches!(component, Component::Normal(_)))
            {
                return Err(Error::QualificationRefusal(format!(
                    "vector {} has invalid input path {}",
                    vector.id, file.path
                )));
            }
        }
    }
    for vector in &corpus.vectors {
        if let Some(parent) = &vector.mutation_of {
            if !ids.contains(parent) {
                return Err(Error::QualificationRefusal(format!(
                    "vector {} mutation_of references unknown vector {}",
                    vector.id, parent
                )));
            }
        }
    }
    for result in &corpus.results {
        if !ids.contains(&result.vector_id) {
            return Err(Error::QualificationRefusal(format!(
                "recorded result {} references unknown vector {}",
                result.run_id, result.vector_id
            )));
        }
    }
    for rollup in &corpus.coverage.criteria_rollups {
        for capability_id in &rollup.capability_ids {
            if !capabilities.contains(capability_id) {
                return Err(Error::QualificationRefusal(format!(
                    "criterion rollup {} references unknown capability {}",
                    rollup.criterion_id, capability_id
                )));
            }
        }
    }
    for rollup in &corpus.coverage.consumer_rollups {
        for capability_id in &rollup.capability_ids {
            if !capabilities.contains(capability_id) {
                return Err(Error::QualificationRefusal(format!(
                    "consumer rollup {:?} references unknown capability {}",
                    rollup.consumer_type, capability_id
                )));
            }
        }
    }
    Ok(())
}

fn fsl_profiles() -> BTreeSet<String> {
    let mut profiles = fsl_semantics::value::DefinitionRole::ALL
        .into_iter()
        .map(|role| role.identity().to_owned())
        .collect::<BTreeSet<_>>();
    profiles.extend(
        fsl_semantics::value::ModelRole::ALL
            .into_iter()
            .map(|role| role.identity().to_owned()),
    );
    profiles.extend(
        fsl_semantics::value::TemporalRole::ALL
            .into_iter()
            .map(|role| role.identity().to_owned()),
    );
    profiles.extend(
        fsl_semantics::value::HeaderLayer::ALL
            .into_iter()
            .map(|layer| layer.identity().to_owned()),
    );
    profiles.extend(
        filament_checked::model::temporal::TemporalProfile::ALL
            .into_iter()
            .map(|profile| profile.identity().to_owned()),
    );
    profiles
}

fn fsl_consumer(value: ConsumerType) -> bool {
    matches!(
        value,
        ConsumerType::Language | ConsumerType::Runtime | ConsumerType::Tool
    )
}
#[implements("FR-350-AC-27", "FR-350-AC-43")]
fn is_fsl_subject(subject: &Subject) -> bool {
    matches!(
        (subject.consumer_type, &subject.operation),
        (ConsumerType::Language, Operation::Compile)
            | (
                ConsumerType::Runtime,
                Operation::Run | Operation::Replay | Operation::Analyze
            )
            | (ConsumerType::Tool, Operation::Format)
    ) || adapters::claims(subject.consumer_type, &subject.operation)
}

/// How the runner treats one `(consumer_type, operation)` pair of a corpus.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SubjectScope {
    /// An adapter executes the pair.
    Handled,
    /// The pair is listed in [`OUT_OF_SCOPE_SUBJECTS`] as not executed.
    OutOfScope,
    /// Neither: such a vector would be skipped without any record.
    Unclaimed,
}

/// Pairs the runner deliberately does not execute, each with the reason. A
/// pair absent from here and from the adapters is a defect (FR-350-AC-46).
pub const OUT_OF_SCOPE_SUBJECTS: &[(&str, &str, &str)] = &[(
    "tool",
    "generate",
    "the generate route needs a driver-owned GenerateExecutor (lowering, backend dispatch); FSL supplies none",
)];

/// Classify one subject pair by the corpus spellings of its parts.
#[implements("FR-350-AC-46")]
pub fn subject_scope(consumer_type: &str, operation: &str) -> SubjectScope {
    let Ok(consumer) =
        serde_json::from_value::<ConsumerType>(Value::String(consumer_type.to_owned()))
    else {
        return SubjectScope::Unclaimed;
    };
    let Ok(operation_kind) = Operation::deserialize(Value::String(operation.to_owned())) else {
        return SubjectScope::Unclaimed;
    };
    let subject = Subject {
        consumer_type: consumer,
        operation: operation_kind,
    };
    if is_fsl_subject(&subject) {
        SubjectScope::Handled
    } else if OUT_OF_SCOPE_SUBJECTS
        .iter()
        .any(|(kind, name, _)| *kind == consumer_type && *name == operation)
    {
        SubjectScope::OutOfScope
    } else {
        SubjectScope::Unclaimed
    }
}

#[implements(
    "FR-350-AC-27",
    "FR-567-AC-12",
    "FR-1062-AC-3",
    "FR-1063-AC-2",
    "FR-1063-AC-3"
)]
#[implements("FR-350-AC-86")]
fn execute_vector_with_analysis(
    vector: &Vector,
    root: &Path,
    limits: &fsl_replay::CallerLimits,
    overrides: &[String],
    schemas: &adapters::Schemas,
    analysis: Option<&dyn crate::qualify::NativeAnalysis>,
    cancel: &fsl_replay::Cancel,
) -> (VectorReport, Option<Vec<u8>>) {
    adapters::with_settlement(
        vector,
        root,
        limits,
        overrides,
        schemas,
        adapters::Dispatch { analysis, cancel },
        |result| settle_execution(vector, result),
    )
}

#[implements("FR-350-AC-27", "FR-567-AC-12", "FR-1061-AC-5", "FR-1061-AC-6")]
fn settle_execution(
    vector: &Vector,
    result: std::result::Result<adapters::Execution, adapters::Failure>,
) -> (VectorReport, Option<Vec<u8>>) {
    match result {
        Ok(result) => {
            let expected = expected_for_vector(vector);
            let outcome = match result.partition {
                adapters::Partition::Result => {
                    settle_vector_for_vector(vector, &expected, &result.actual)
                }
                adapters::Partition::Unsupported => {
                    if protocol_projection_matches(vector, &expected, &result.actual)
                        .unwrap_or_else(|| matches_expected(&expected, &result.actual))
                    {
                        VectorOutcome::Passed
                    } else {
                        VectorOutcome::Unsupported
                    }
                }
                adapters::Partition::Incomplete => {
                    if protocol_projection_matches(vector, &expected, &result.actual)
                        .unwrap_or_else(|| matches_expected(&expected, &result.actual))
                    {
                        VectorOutcome::Passed
                    } else {
                        VectorOutcome::Incomplete
                    }
                }
                adapters::Partition::ToolFailure => VectorOutcome::ToolFailure,
            };
            (
                VectorReport {
                    id: vector.id.clone(),
                    outcome,
                    expected,
                    actual: result.actual,
                },
                result.bytes,
            )
        }
        Err(failure) => (
            vector_failure(
                vector,
                vector.expected.clone(),
                VectorOutcome::ToolFailure,
                serde_json::to_value(failure).expect("adapter failures contain only JSON values"),
            ),
            None,
        ),
    }
}

fn expected_for_vector(vector: &Vector) -> Expected {
    if vector.subject.consumer_type == ConsumerType::Language
        && vector.subject.operation.as_str() == "export"
    {
        current_fsl_export_expectation(&vector.expected)
    } else {
        vector.expected.clone()
    }
}

fn current_fsl_export_expectation(expected: &Expected) -> Expected {
    let mut expected = expected.clone();
    let Expected::Value { value } = &mut expected else {
        return expected;
    };
    let Some(generator) = value.pointer_mut("/export/package/generator") else {
        return expected;
    };
    if generator["identity"] == "filament-spec-language"
        && generator["version"].is_string()
    {
        // The package header reports the FSL build version, while the
        // published export oracle records the version that authored the
        // vector. Keep that volatile producer metadata current at settlement.
        generator["version"] = Value::String(env!("CARGO_PKG_VERSION").to_owned());
    }
    expected
}

fn matches_expected(expected: &Expected, actual: &Value) -> bool {
    match expected {
        Expected::Value { value } => json_equal(value, actual),
        Expected::Refusal {
            code,
            cause,
            details,
        } => {
            actual.get("code").and_then(Value::as_str) == Some(code)
                && actual.get("cause").and_then(Value::as_str) == Some(cause)
                && details.as_object().is_some_and(|details| {
                    details.iter().all(|(name, expected)| {
                        actual
                            .get(name)
                            .is_some_and(|value| json_equal(expected, value))
                    })
                })
        }
    }
}

fn vector_failure(
    vector: &Vector,
    expected: Expected,
    outcome: VectorOutcome,
    actual: Value,
) -> VectorReport {
    VectorReport {
        id: vector.id.clone(),
        outcome,
        expected,
        actual: Deep::new(actual),
    }
}

fn settle_vector(expected: &Expected, actual: &Value) -> VectorOutcome {
    match expected {
        Expected::Value { value } if json_equal(value, actual) => VectorOutcome::Passed,
        Expected::Refusal { .. } if matches_expected(expected, actual) => VectorOutcome::Passed,
        _ if matches!(
            actual
                .get("code")
                .and_then(Value::as_str)
                .and_then(Code::from_code),
            Some(Code::UnknownRequiredFeature | Code::UnsupportedProjection)
        ) =>
        {
            VectorOutcome::Unsupported
        }
        _ if actual
            .get("code")
            .and_then(Value::as_str)
            .and_then(Code::from_code)
            .is_some_and(|code| {
                matches!(code, Code::ResourceExhausted | Code::StageLimitExceeded)
            }) =>
        {
            VectorOutcome::Incomplete
        }
        _ => VectorOutcome::Failed,
    }
}

#[implements("FR-350-AC-27")]
fn settle_vector_for_vector(vector: &Vector, expected: &Expected, actual: &Value) -> VectorOutcome {
    match protocol_projection_matches(vector, expected, actual) {
        Some(true) => VectorOutcome::Passed,
        Some(false) => VectorOutcome::Failed,
        None => settle_vector(expected, actual),
    }
}

fn protocol_projection_matches(
    vector: &Vector,
    expected: &Expected,
    actual: &Value,
) -> Option<bool> {
    match expected {
        Expected::Value { value } => protocol_exploration_counts_equal(vector, value, actual),
        Expected::Refusal { .. } => None,
    }
}

/// FR-336: protocol model-check exploration counts vary with traversal order;
/// validate both complete native outcomes, then project only the three named
/// count members before the otherwise exact typed comparison.
#[implements("FR-350-AC-27")]
fn protocol_exploration_counts_equal(
    vector: &Vector,
    expected: &Value,
    actual: &Value,
) -> Option<bool> {
    if vector.subject.consumer_type != ConsumerType::Tool
        || vector.subject.operation != Operation::Analyze
    {
        return None;
    }

    let mentions_protocol_temporal = |outcome: &Value| {
        outcome
            .get("items")
            .and_then(Value::as_array)
            .is_some_and(|items| {
                items.iter().any(|item| {
                    item.get("request").is_some_and(|request| {
                        request.get("kind").and_then(Value::as_str) == Some("temporal-satisfaction")
                            && request
                                .pointer("/temporal/subject/protocol")
                                .is_some_and(Value::is_object)
                    })
                })
            })
    };
    if !mentions_protocol_temporal(expected) && !mentions_protocol_temporal(actual) {
        return None;
    }

    let validate = |outcome: &Value| {
        fsl_foundation::canonical_json::encode_value(outcome)
            .ok()
            .and_then(|bytes| fsl_replay::read_outcome_document(&bytes).ok())
    };
    let Some(expected_document) = validate(expected) else {
        return Some(false);
    };
    let Some(actual_document) = validate(actual) else {
        return Some(false);
    };
    if expected_document.operation() != fsl_replay::outcome::Operation::Analyze
        || actual_document.operation() != fsl_replay::outcome::Operation::Analyze
        || !protocol_exploration_counts_are_canonical(expected_document.items())
        || !protocol_exploration_counts_are_canonical(actual_document.items())
    {
        return Some(false);
    }

    let project = |outcome: &Value, items: &[Value]| {
        let mut projected = outcome.clone();
        let Some(projected_items) = projected.get_mut("items").and_then(Value::as_array_mut) else {
            return projected;
        };
        for (item, validated_item) in projected_items.iter_mut().zip(items) {
            let is_result = validated_item
                .pointer("/accounting/settled_by")
                .and_then(Value::as_str)
                == Some("result");
            let is_protocol_temporal = validated_item
                .pointer("/request/kind")
                .and_then(Value::as_str)
                == Some("temporal-satisfaction")
                && validated_item
                    .pointer("/request/temporal/subject/protocol")
                    .is_some_and(Value::is_object);
            if !is_result || !is_protocol_temporal {
                continue;
            }
            if let Some(exploration) = item.get_mut("exploration").and_then(Value::as_object_mut) {
                for member in ["states", "transitions", "automaton_states"] {
                    if let Some(count) = exploration.get_mut(member) {
                        *count = Value::Null;
                    }
                }
            }
        }
        projected
    };
    let expected = project(expected, expected_document.items());
    let actual = project(actual, actual_document.items());
    Some(json_equal(&expected, &actual))
}

fn protocol_exploration_counts_are_canonical(items: &[Value]) -> bool {
    items.iter().all(|item| {
        let is_result = item
            .pointer("/accounting/settled_by")
            .and_then(Value::as_str)
            == Some("result");
        let is_protocol_temporal = item.pointer("/request/kind").and_then(Value::as_str)
            == Some("temporal-satisfaction")
            && item
                .pointer("/request/temporal/subject/protocol")
                .is_some_and(Value::is_object);
        if !is_result || !is_protocol_temporal {
            return true;
        }
        match item.get("exploration") {
            None => true,
            Some(Value::Object(exploration)) => ["states", "transitions", "automaton_states"]
                .into_iter()
                .all(|member| {
                    exploration
                        .get(member)
                        .and_then(Value::as_str)
                        .is_some_and(is_canonical_u64)
                }),
            Some(_) => false,
        }
    })
}

fn is_canonical_u64(value: &str) -> bool {
    !value.is_empty()
        && value.bytes().all(|byte| byte.is_ascii_digit())
        && (value == "0" || !value.starts_with('0'))
        && value.parse::<u64>().is_ok()
}

/// Report each required class for which the corpus authors no vector for the
/// capability, whether or not any selected subject executes it. The gap is
/// reported apart from the per-class counts.
#[implements(
    "FSpec-FR-311-AC-5",
    "FSpec-FR-311-AC-6",
    "FSpec-FR-336-AC-18",
    "FR-350-AC-48"
)]
fn required_vector_gaps(vectors: &[Vector], capability_id: &str) -> Vec<RequiredVectorGap> {
    REQUIRED_VECTOR_CLASSES
        .into_iter()
        .filter(|class| {
            !vectors
                .iter()
                .any(|vector| vector.capability_id == capability_id && vector.class == *class)
        })
        .map(|class| RequiredVectorGap {
            capability: capability_id.to_owned(),
            class,
            code: "missing-required-vector",
        })
        .collect()
}

fn settle(outcomes: &[(String, VectorOutcome)]) -> CapabilityOutcome {
    if outcomes.is_empty() {
        return CapabilityOutcome::Uncovered;
    }
    for (outcome, capability) in [
        (VectorOutcome::Failed, CapabilityOutcome::Failed),
        (VectorOutcome::ToolFailure, CapabilityOutcome::ToolFailure),
        (VectorOutcome::Unsupported, CapabilityOutcome::Unsupported),
        (VectorOutcome::Incomplete, CapabilityOutcome::Incomplete),
    ] {
        if outcomes.iter().any(|(_, got)| *got == outcome) {
            return capability;
        }
    }
    CapabilityOutcome::Passed
}

fn matches_outcome(capability: CapabilityOutcome, vector: VectorOutcome) -> bool {
    match capability {
        CapabilityOutcome::Failed => vector == VectorOutcome::Failed,
        CapabilityOutcome::ToolFailure => vector == VectorOutcome::ToolFailure,
        CapabilityOutcome::Unsupported => vector == VectorOutcome::Unsupported,
        CapabilityOutcome::Incomplete => vector == VectorOutcome::Incomplete,
        _ => false,
    }
}

fn count_outcomes(capabilities: &[CapabilityReport]) -> Counts {
    let mut counts = Counts {
        passed: 0,
        failed: 0,
        tool_failure: 0,
        unsupported: 0,
        incomplete: 0,
        uncovered: 0,
    };
    for capability in capabilities {
        match capability.outcome {
            CapabilityOutcome::Passed => counts.passed += 1,
            CapabilityOutcome::Failed => counts.failed += 1,
            CapabilityOutcome::ToolFailure => counts.tool_failure += 1,
            CapabilityOutcome::Unsupported => counts.unsupported += 1,
            CapabilityOutcome::Incomplete => counts.incomplete += 1,
            CapabilityOutcome::Uncovered => counts.uncovered += 1,
        }
    }
    counts
}

#[implements("FR-352-AC-4", "FR-352-AC-5", "FR-352-AC-6")]
fn render_text(report: &Report) -> String {
    let label = if report.default_scope {
        "complete-v1"
    } else {
        "qualification"
    };
    let mut output = format!("{label}: {}\n", report.verdict);
    output.push_str(&format!(
        "scope: {}\ncoverage: {}/{} ({:.0}%)\n",
        report.scope.join(", "),
        report.coverage.passed,
        report.coverage.in_scope,
        report.coverage.percent
    ));
    output.push_str(&format!(
        "counts: passed={} failed={} tool-failure={} unsupported={} incomplete={} uncovered={}\n",
        report.counts.passed,
        report.counts.failed,
        report.counts.tool_failure,
        report.counts.unsupported,
        report.counts.incomplete,
        report.counts.uncovered
    ));
    for part in &report.parts {
        output.push_str(&format!("part {}: {}\n", part.part, part.result.as_str()));
        for failure in &part.failures {
            output.push_str(&format!("  {failure}\n"));
        }
    }
    output.push_str(&format!(
        "inventory: {} capabilities\n",
        report.inventory.len()
    ));
    for row in &report.inventory {
        output.push_str(&format!(
            "inventory/{}: {} positive={} refusal={} result={}\n",
            row.capability_id, row.class, row.positive, row.refusal, row.result
        ));
    }
    for capability in &report.capabilities {
        output.push_str(&format!(
            "{}: {:?} [{}]\n",
            capability.capability_id,
            capability.outcome,
            capability.deciding_vector_ids.join(", ")
        ));
        for gap in &capability.gaps {
            output.push_str(&format!(
                "  gap {} {}: {}\n",
                gap.capability, gap.class, gap.code
            ));
        }
        for (class, counts) in &capability.vector_counts {
            output.push_str(&format!(
                "  class {class}: selected={} executed={} unexecuted={} passed={} failed={} unsupported={} incomplete={} tool-failure={}\n",
                counts.selected,
                counts.executed,
                counts.unexecuted,
                counts.outcomes.passed,
                counts.outcomes.failed,
                counts.outcomes.unsupported,
                counts.outcomes.incomplete,
                counts.outcomes.tool_failure,
            ));
        }
    }
    output
}

/// One inventory capability in the coverage report.
#[derive(Debug, Serialize)]
struct InventoryRow {
    capability_id: String,
    class: &'static str,
    /// Positive vectors executed in this run.
    positive: usize,
    /// Refusal vectors executed in this run.
    refusal: usize,
    /// The settled result; `missing-primary` when the corpus has no
    /// `coverage.primary` row for the capability.
    result: String,
}

/// Every inventory capability, ascending by id. This lists; the normative
/// full-inventory gap and its failure are the policy model's, not this report's.
fn inventory_rows(
    inventory: &[filament_specification::InventoryCapability<'_>],
    primary: &[Capability],
    capabilities: &[CapabilityReport],
) -> Vec<InventoryRow> {
    let mut rows = inventory
        .iter()
        .map(|row| {
            let settled = capabilities
                .iter()
                .find(|capability| capability.capability_id == row.id);
            let executed = |class: &str| {
                settled
                    .and_then(|capability| capability.vector_counts.get(class))
                    .map_or(0, |counts| counts.executed)
            };
            let has_primary = primary.iter().any(|cap| cap.capability_id == row.id);
            InventoryRow {
                capability_id: row.id.to_owned(),
                class: match row.class {
                    filament_specification::CapabilityClass::Required => "required",
                    filament_specification::CapabilityClass::Integrity => "integrity",
                },
                positive: executed("positive"),
                refusal: executed("refusal"),
                result: match settled {
                    _ if !has_primary => "missing-primary".to_owned(),
                    Some(capability) => format!("{:?}", capability.outcome).to_ascii_lowercase(),
                    None => "out-of-scope".to_owned(),
                },
            }
        })
        .collect::<Vec<_>>();
    rows.sort_by(|left, right| left.capability_id.cmp(&right.capability_id));
    rows
}

fn json_equal(left: &Value, right: &Value) -> bool {
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
        match (left, right) {
            (Value::Array(left), Value::Array(right)) if left.len() == right.len() => {
                pending.extend(left.iter().zip(right))
            }
            (Value::Object(left), Value::Object(right)) if left.len() == right.len() => {
                for (name, left) in left {
                    let Some(right) = right.get(name) else {
                        return false;
                    };
                    pending.push((left, right));
                }
            }
            (Value::Array(_) | Value::Object(_), _) | (_, Value::Array(_) | Value::Object(_)) => {
                return false
            }
            (left, right) if left != right => return false,
            _ => {}
        }
    }
    true
}

/// Test-harness assertions using the normal production analysis port.
#[cfg(feature = "test-support")]
pub mod native_analysis_controls;

#[cfg(test)]
mod tests {
    use super::{
        current_fsl_export_expectation, json_equal, protocol_projection_matches, ConsumerType,
        Expected, Operation, Subject, Vector,
    };
    use fsl_foundation::unique_json::{self, Deep};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-350-AC-27")]
    fn export_expectation_uses_current_fsl_build_version_without_mutating_corpus_value() {
        use serde_json::json;

        let authored = Expected::Value {
            value: Deep::new(json!({
                "export": {
                    "package": {
                        "generator": {
                            "identity": "filament-spec-language",
                            "version": "0.4.2"
                        }
                    }
                }
            })),
        };
        let effective = current_fsl_export_expectation(&authored);
        let Expected::Value { value: effective } = effective else {
            panic!("export vector remains a value expectation");
        };
        let Expected::Value { value: authored } = authored else {
            panic!("export vector remains an authored value");
        };

        assert_eq!(
            effective["export"]["package"]["generator"]["version"],
            env!("CARGO_PKG_VERSION")
        );
        assert_eq!(
            authored["export"]["package"]["generator"]["version"],
            "0.4.2"
        );

        let unrelated = Expected::Value {
            value: Deep::new(json!({
                "export": {
                    "package": {
                        "generator": {
                            "identity": "other-generator",
                            "version": "0.4.2"
                        }
                    }
                }
            })),
        };
        let Expected::Value { value: unrelated } = current_fsl_export_expectation(&unrelated)
        else {
            panic!("unrelated export remains a value expectation");
        };
        assert_eq!(
            unrelated["export"]["package"]["generator"]["version"],
            "0.4.2"
        );
    }

    #[test]
    #[trace("FR-350-AC-85")]
    fn cancellation_at_dispatch_boundaries_discards_even_the_last_completed_vector() {
        use fsl_replay::{Cancel, CancelCause};
        use serde_json::json;

        let fspec = super::fspec_dir();
        let directory = tempfile::tempdir().unwrap();
        let root = directory.path();
        let source = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction Keep using v(): Boolean pure { true }\n";
        std::fs::write(root.join("unit.native"), source).unwrap();
        let format = |id| {
            json!({
                "id":id, "capability_id":"V1-TOOL-004", "class":"positive",
                "subject":{"consumer_type":"tool","operation":"format"},
                "applicability":{"consumer_types":["tool"]},
                "input":{"files":[{"kind":"source","path":"unit.native"}]},
                "expected":{"disposition":"value","value":source}
            })
        };
        let corpus = json!({
            "contract_version":"filament.conformance-corpus/v1",
            "vectors":[format("first"),format("last")], "results":[],
            "coverage":{"primary":[{"capability_id":"V1-TOOL-004",
                "applicability":{"consumer_types":["tool"],
                    "semantic_profiles":["filament.value.complete/v1"]}}],
                "criteria_rollups":[], "consumer_rollups":[]}
        });
        std::fs::write(
            root.join("complete-v1.json"),
            serde_json_canonicalizer::to_vec(&corpus).unwrap(),
        )
        .unwrap();
        let args = ["--corpus".into(), root.as_os_str().to_owned()];
        for (stop_after, cause) in [
            (0, CancelCause::Requested),
            (1, CancelCause::Deadline),
            (2, CancelCause::Requested),
        ] {
            let prepared = super::prepare(fspec.path(), &args).unwrap();
            let selection = super::ResolvedSelection::resolve(&prepared);
            assert_eq!(selection.vector_ids.len(), 2);
            let cancel = Cancel::new();
            let mut dispatched = Vec::new();
            if stop_after == 0 {
                cancel.cancel(cause);
            }
            let error = super::execute_prepared(
                prepared,
                &selection,
                Some(&[]),
                None,
                &cancel,
                |vector, root, limits, overrides, schemas| {
                    dispatched.push(vector.id.clone());
                    let result = super::execute_vector_with_analysis(
                        vector, root, limits, overrides, schemas, None, &cancel,
                    );
                    assert!(result.0.actual.as_str().unwrap().contains("function Keep"));
                    assert!(result.1.is_some());
                    if dispatched.len() == stop_after {
                        cancel.cancel(cause);
                    }
                    result
                },
            )
            .err()
            .expect("no partial execution or verdict");
            assert_eq!(dispatched, &["first", "last"][..stop_after]);
            assert!(matches!(error, crate::Error::Cancelled(original) if original == cause));
            assert_eq!(error.code(), crate::Code::Qualification);
            assert_eq!(error.exit_code(), 2);
            assert!(error.to_string().contains("cancelled"));
        }
    }

    #[trace("FR-350-AC-27")]
    #[test]
    fn protocol_analyze_oracle_ignores_only_exploration_counts() {
        let fspec = super::fspec_dir();
        let fixture = fspec
            .path()
            .join("proposals/conformance-corpus-v1/fixtures/inputs/run-007-expected.json");
        let expected_bytes = std::fs::read(fixture).expect("published complete outcome fixture");
        let mut expected: serde_json::Value = serde_json::from_slice(&expected_bytes).unwrap();
        let expected = &mut expected["positive"]["value"];
        expected["items"][0]["request"]["kind"] = serde_json::json!("temporal-satisfaction");
        expected["items"][0]["request"]
            .as_object_mut()
            .unwrap()
            .remove("population");
        expected["items"][0]["request"]
            .as_object_mut()
            .unwrap()
            .remove("recording");
        expected["items"][0]["request"]["temporal"]["subject"] = serde_json::json!({
            "protocol": {
                "protocol": "R",
                "over": {"reference": {"population": "ix://test/fill/cells", "key": "x"}},
                "roles": {"r": {"type": "model-binding", "selection": "test/fill"}}
            }
        });
        // This local comparison fixture is protocol-temporal model checking,
        // not the seed's recording conformance. Keep its complete envelope,
        // but remove the disjoint recording payload from both wire locations.
        let item = expected["items"][0].as_object_mut().unwrap();
        for member in ["closure", "global", "obligations", "recording"] {
            assert!(
                item.remove(member).is_some(),
                "the recording seed holds {member}"
            );
        }
        let record = item
            .get_mut("record")
            .and_then(serde_json::Value::as_object_mut)
            .unwrap();
        for member in ["closure", "global", "obligations", "recording"] {
            assert!(
                record.remove(member).is_some(),
                "the recording record holds {member}"
            );
        }
        expected["items"][0]["exploration"] = serde_json::json!({
            "states": "4", "transitions": "6", "automaton_states": "2"
        });
        let validate = |outcome: &serde_json::Value| {
            let bytes = fsl_foundation::canonical_json::encode_value(outcome)
                .expect("projected outcome is valid JSON");
            fsl_replay::read_outcome_document(&bytes)
        };
        assert!(
            validate(expected).is_ok(),
            "published fixture projection must remain a valid typed outcome: {:?}",
            validate(expected).err()
        );
        let mut actual = expected.clone();
        actual["items"][0]["exploration"] = serde_json::json!({
            "states": "7", "transitions": "12", "automaton_states": "5"
        });
        assert!(
            validate(&actual).is_ok(),
            "the count-only peer is also a complete typed outcome"
        );
        let vector = Vector {
            id: "projection-regression".to_owned(),
            capability_id: "V1-PROT-014".to_owned(),
            class: "positive".to_owned(),
            mutation_of: None,
            subject: Subject {
                consumer_type: ConsumerType::Tool,
                operation: Operation::Analyze,
            },
            applicability: super::VectorApplicability {
                consumer_types: vec![ConsumerType::Tool],
            },
            input: super::Input { files: Vec::new() },
            expected: Expected::Value {
                value: Deep::new(expected.clone()),
            },
        };

        assert_eq!(
            super::protocol_exploration_counts_equal(&vector, expected, &actual),
            Some(true),
            "all three protocol exploration counts may differ"
        );
        assert_eq!(
            protocol_projection_matches(&vector, &vector.expected, &actual),
            Some(true)
        );
        actual["items"][0]["claim_name"] = serde_json::json!("mutated");
        assert_eq!(
            super::protocol_exploration_counts_equal(&vector, expected, &actual),
            Some(false),
            "a non-excluded request member remains exact"
        );

        for invalid_count in [
            serde_json::json!("04"),
            serde_json::json!("18446744073709551616"),
            serde_json::json!(4),
        ] {
            let mut malformed = expected.clone();
            malformed["items"][0]["exploration"]["states"] = invalid_count;
            assert_eq!(
                super::protocol_exploration_counts_equal(&vector, expected, &malformed),
                Some(false),
                "only canonical unsigned 64-bit count strings are admitted"
            );
            assert_eq!(
                super::settle_vector_for_vector(
                    &vector,
                    &Expected::Value {
                        value: Deep::new(malformed.clone()),
                    },
                    &malformed,
                ),
                super::VectorOutcome::Failed,
                "identically malformed expected and actual outcomes still fail"
            );
        }
        let mut missing_count = expected.clone();
        missing_count["items"][0]["exploration"]
            .as_object_mut()
            .unwrap()
            .remove("transitions");
        assert_eq!(
            super::protocol_exploration_counts_equal(&vector, expected, &missing_count),
            Some(false),
            "an exploration must report all three counts"
        );
    }

    #[trace("FR-350-AC-48")]
    #[test]
    fn published_tool010_fixture_authors_both_required_vector_classes() {
        let fspec = super::fspec_dir();
        let corpus_path = fspec
            .path()
            .join("proposals/conformance-corpus-v1/fixtures/complete-v1.json");
        let bytes = std::fs::read(corpus_path).expect("published complete-v1 fixture");
        let corpus: super::Corpus =
            serde_json::from_slice(&bytes).expect("published corpus has the declared shape");
        assert!(
            super::required_vector_gaps(&corpus.vectors, "V1-TOOL-010").is_empty(),
            "the published fixture authors both required classes for V1-TOOL-010"
        );
    }

    fn monitor_only_corpus(fspec: &std::path::Path) -> tempfile::TempDir {
        let fixtures = fspec.join("proposals/conformance-corpus-v1/fixtures");
        let corpus_root = tempfile::tempdir().expect("a corpus scratch directory");
        std::fs::create_dir(corpus_root.path().join("inputs"))
            .expect("the fixture input directory");
        std::fs::copy(
            fixtures.join("complete-v1.json"),
            corpus_root.path().join("complete-v1.json"),
        )
        .expect("copy the valid corpus fixture");
        std::fs::copy(
            fixtures.join("inputs/native.native"),
            corpus_root.path().join("inputs/native.native"),
        )
        .expect("copy the valid vector input");
        let corpus_path = corpus_root.path().join("complete-v1.json");
        let mut corpus: serde_json::Value =
            serde_json::from_slice(&std::fs::read(&corpus_path).unwrap()).unwrap();
        // This synthetic monitor fixture retains no published language or
        // protocol coverage facts from the complete corpus.
        corpus["coverage"]["primary"]
            .as_array_mut()
            .expect("primary coverage rows")
            .truncate(1);
        corpus["vectors"]
            .as_array_mut()
            .expect("published vectors")
            .truncate(1);
        // The synthetic monitor subject has no recorded language runs.
        corpus["results"] = serde_json::json!([]);
        // The complete corpus can include criteria that name capabilities
        // omitted from this monitor-only view.
        corpus["coverage"]["criteria_rollups"] = serde_json::json!([]);
        corpus["coverage"]["primary"][0]["capability_id"] = serde_json::json!("CAP-F");
        corpus["coverage"]["primary"][0]["applicability"]["consumer_types"] =
            serde_json::json!(["monitor"]);
        corpus["vectors"][0]["capability_id"] = serde_json::json!("CAP-F");
        corpus["vectors"][0]["subject"]["consumer_type"] = serde_json::json!("monitor");
        corpus["vectors"][0]["applicability"]["consumer_types"] = serde_json::json!(["monitor"]);
        corpus["coverage"]["consumer_rollups"] = serde_json::json!([{
            "consumer_type": "monitor",
            "capability_ids": ["CAP-F"]
        }]);
        std::fs::write(
            &corpus_path,
            serde_json_canonicalizer::to_vec(&corpus).expect("canonical corpus bytes"),
        )
        .expect("write the monitor-only corpus");
        corpus_root
    }

    #[trace("TC-881", "FR-353-AC-5")]
    #[test]
    fn empty_scope_refusal_carries_typed_cause_and_locus() {
        let fspec = super::fspec_dir();
        let corpus_root = monitor_only_corpus(fspec.path());

        let operands = vec!["--corpus".into(), corpus_root.path().as_os_str().to_owned()];
        let refusal = match super::prepare(fspec.path(), &operands) {
            Err(refusal) => refusal,
            Ok(_) => panic!("the monitor-only default scope is empty"),
        };
        assert!(matches!(
            refusal,
            crate::error::Error::QualificationScopeRefusal {
                cause: crate::error::QualificationCause::EmptyScope,
                locus: crate::error::QualificationLocus::ResolvedScope,
            }
        ));
        assert_eq!(refusal.code(), crate::error::Code::Qualification);
        assert_eq!(refusal.exit_code(), 2);
    }

    #[trace("TC-881", "FR-353-AC-5")]
    #[test]
    fn explicitly_selected_monitor_capability_is_uncovered() {
        let fspec = super::fspec_dir();
        let corpus = monitor_only_corpus(fspec.path());
        let operands = vec![
            "--corpus".into(),
            corpus.path().as_os_str().to_owned(),
            "--capability".into(),
            "CAP-F".into(),
        ];
        let parity = |_corpus: &std::path::Path, _selection: &super::ResolvedSelection| {
            Ok(crate::qualify::PartReport {
                part: "parity",
                result: crate::qualify::PartResult::Passed,
                failures: Vec::new(),
            })
        };
        let execution =
            super::execute_with_parts_and_parity(fspec.path(), &operands, Some(&[]), Some(&parity))
                .expect("the explicitly selected capability settles as a report");
        assert_eq!(execution.outcome.code, 1);
        let report: serde_json::Value =
            serde_json::from_str(&execution.outcome.stdout).expect("a qualification report");
        assert_eq!(report["scope"], serde_json::json!(["CAP-F"]));
        assert_eq!(report["verdict"], "not-qualified");
        assert_eq!(report["capabilities"][0]["outcome"], "uncovered");
        assert_eq!(report["coverage"]["passed"], 0);
        assert_eq!(report["coverage"]["in_scope"], 1);
    }

    /// Qualification as the command runs it. With `test-support` the
    /// generated parity units are few, because no test here asserts anything
    /// about them.
    fn qualify(
        fspec: &std::path::Path,
        operands: &[std::ffi::OsString],
    ) -> crate::error::Result<super::Execution> {
        #[cfg(feature = "test-support")]
        let execution = crate::qualify::execute(&crate::qualify::QualifyInputs {
            cancel: None,
            fspec: fspec.to_path_buf(),
            operands: operands.to_vec(),
            matrix: None,
            parity: None,
            parity_count: Some(8),
        });
        #[cfg(not(feature = "test-support"))]
        let execution = super::execute_with_fspec(fspec, operands);
        execution
    }

    #[test]
    fn rejects_duplicate_object_members() {
        assert!(unique_json::read(br#"{"a":1,"a":2}"#)
            .unwrap_err()
            .to_string()
            .contains("duplicate object key a"));
        assert!(
            unique_json::read(br#"{"contract_version":1,"contract\u005fversion":2}"#)
                .unwrap_err()
                .to_string()
                .contains("duplicate object key contract_version")
        );
    }

    #[trace("TC-1325", "FR-350-AC-11")]
    #[test]
    fn deep_json_keeps_numeric_facts_and_rejects_escaped_duplicate_members() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let depth = 1_000;
                let mut bytes = b"[".repeat(depth);
                bytes.extend_from_slice(
                    br#"{"wide":18446744073709551615,"negative_zero":-0.0,"exponent":1e2}"#,
                );
                bytes.extend_from_slice(&b"]".repeat(depth));
                let value = unique_json::read(&bytes)
                    .expect("nesting costs input bytes, not a fixed depth cap");
                let mut leaf = &*value;
                for _ in 0..depth {
                    leaf = &leaf.as_array().expect("one retained array per layer")[0];
                }
                assert_eq!(leaf["wide"].as_u64(), Some(u64::MAX));
                assert!(leaf["negative_zero"]
                    .as_f64()
                    .expect("a supplied JSON float")
                    .is_sign_negative());
                assert_eq!(
                    leaf["exponent"],
                    serde_json::from_str::<serde_json::Value>("1e2").unwrap()
                );

                let mut duplicate = b"[".repeat(depth);
                duplicate.extend_from_slice(br#"{"a":1,"\u0061":2}"#);
                duplicate.extend_from_slice(&b"]".repeat(depth));
                let error = unique_json::read(&duplicate)
                    .expect_err("decoded duplicate names remain refused at depth");
                assert!(
                    error.to_string().contains("duplicate object key"),
                    "{error}"
                );
            })
            .expect("spawn the bounded-stack JSON control")
            .join()
            .expect("deep parsing, refusal and release do not overflow");
    }

    #[trace("TC-875", "FR-350-AC-1", "FR-350-AC-5", "FR-350-AC-11")]
    #[test]
    fn deep_value_serialization_preserves_the_existing_json_scalar_contract() {
        let value = serde_json::json!({
            "wide": u64::MAX,
            "negative_zero": -0.0,
            "exponent": 1e100,
            "nested": [null, true, {"escaped": "\"\\\n😀"}]
        });
        let bytes = Deep::text_of(&value).expect("existing scalar facts encode");
        assert_eq!(bytes, serde_json::to_vec(&value).unwrap());
        let document = filament_canonical::read(&bytes, u64::MAX).unwrap();
        assert_eq!(
            filament_canonical::to_vec(&document, filament_canonical::Limits::new(u64::MAX))
                .unwrap(),
            serde_json_canonicalizer::to_vec(&value).unwrap(),
        );
        let read = unique_json::read(&bytes).unwrap();
        assert!(json_equal(&value, &read));
        assert_eq!(serde_json::to_vec(&read).unwrap(), bytes);
    }

    #[trace("TC-875", "FR-350-AC-1", "FR-350-AC-5", "FR-350-AC-11")]
    #[test]
    fn a_fifty_thousand_deep_oracle_returns_failed_and_releases_its_report() {
        // The parity part is stubbed and the lifecycle matrix is empty: the
        // generated parity run and the lifecycle matrix each need more than
        // 512 KiB of stack in a debug build and have no part in the oracle path.
        let parity = |_corpus: &std::path::Path, _selection: &super::ResolvedSelection| {
            Ok(crate::qualify::PartReport {
                part: "parity",
                result: crate::qualify::PartResult::Passed,
                failures: Vec::new(),
            })
        };
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(move || {
                let fspec = crate::test_support::published_files_dir("proposals/");
                let mut nested = b"[".repeat(50_000);
                nested.push(b'0');
                nested.extend_from_slice(&b"]".repeat(50_000));
                let oracle = unique_json::read(&nested).unwrap();
                let copy = oracle.clone();
                assert!(json_equal(&oracle, &copy));
                drop(copy);

                for refusal in [false, true] {
                    let directory = tempfile::tempdir().unwrap();
                    let corpus_root = directory.path();
                    std::fs::write(corpus_root.join("unit.native"),
                        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction f using v(x: Int[0,9]): Int[0,9] pure { x }\n").unwrap();
                    let expected = if refusal {
                        serde_json::json!({"disposition":"refusal", "code":"ill_typed", "cause":"type-mismatch", "details":{"deep":null}})
                    } else {
                        serde_json::json!({"disposition":"value", "value":null})
                    };
                    let mut corpus = Deep::new(serde_json::json!({
                        "contract_version":"filament.conformance-corpus/v1",
                        "vectors":[{"id":"V1-TOOL-004-depth", "capability_id":"V1-TOOL-004", "class":"positive", "subject":{"consumer_type":"tool", "operation":"format"}, "applicability":{"consumer_types":["tool"]}, "input":{"files":[{"kind":"source", "path":"unit.native"}]}, "expected":expected}],
                        "results":[],
                        "coverage":{"primary":[{"capability_id":"V1-TOOL-004", "applicability":{"consumer_types":["tool"], "semantic_profiles":["filament.value.complete/v1"]}}], "criteria_rollups":[], "consumer_rollups":[]}
                    }));
                    let expected = &mut corpus["vectors"][0]["expected"];
                    if refusal {
                        expected["details"]["deep"] = oracle.clone().into_inner();
                    } else {
                        expected["value"] = oracle.clone().into_inner();
                    }
                    std::fs::write(corpus_root.join("complete-v1.json"), Deep::text_of(&corpus).unwrap()).unwrap();
                    let arguments = [
                        "--corpus".into(), corpus_root.as_os_str().to_owned(),
                    ];
                    let execution = super::execute_with_parts_and_parity(fspec.path(), &arguments, Some(&[]), Some(&parity))
                        .expect("a mismatching deep oracle settles rather than aborting");
                    assert_eq!(execution.outcome.code, 1);
                    let report = unique_json::read(execution.outcome.stdout.as_bytes()).unwrap();
                    assert_eq!(report["capabilities"][0]["vectors"][0]["outcome"], "failed");
                    assert!(report["capabilities"][0]["vectors"][0]["actual"]
                        .as_str()
                        .expect("the real formatter succeeded before oracle comparison")
                        .contains("function f"));
                    assert_eq!(report["verdict"], "not-qualified");
                    let expected = &report["capabilities"][0]["vectors"][0]["expected"];
                    let retained = if refusal { &expected["details"]["deep"] } else { &expected["value"] };
                    assert!(json_equal(&oracle, retained), "the complete oracle is retained in the report");
                    let repeated = super::execute_with_parts_and_parity(fspec.path(), &arguments, Some(&[]), Some(&parity))
                        .expect("the repeated complete qualification remains admitted");
                    assert_eq!(execution.outcome.stdout, repeated.outcome.stdout);

                    // An invalid disposition retains the same deep payload.
                    // Schema diagnostics must identify the obligation's
                    // location without recursively printing that payload.
                    corpus["vectors"][0]["expected"]["disposition"] =
                        serde_json::json!("not-a-disposition");
                    std::fs::write(
                        corpus_root.join("complete-v1.json"),
                        Deep::text_of(&corpus).unwrap(),
                    ).unwrap();
                    let failure = match super::execute_with_parts_and_parity(fspec.path(), &arguments, Some(&[]), Some(&parity)) {
                        Err(failure) => failure,
                        Ok(_) => panic!("an invalid deep oracle refuses before execution"),
                    };
                    assert!(matches!(failure, crate::error::Error::QualificationRefusal(_)));
                    assert!(failure.to_string().contains("/vectors/0/expected"));
                }
            })
            .expect("spawn the bounded-stack complete qualification control")
            .join()
            .expect("corpus admission, comparison, report serialization and cleanup do not overflow");
    }
}
