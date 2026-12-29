// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1047: what a request document holds, in one place. The request shape
//! of each request format below names its required members, its one-of
//! groups and the values of its example. The same shape reports every
//! missing member at once (`admit`) and writes the example
//! (`request_example`), so a refusal and the example it points a caller at
//! cannot disagree. The table of formats each entry family reads and every
//! message template are in this module.

use ix_trace_rs::implements;
use std::collections::BTreeMap;

use fsl_foundation::wire_format::WireFormat;
use fsl_foundation::Code;
use fsl_replay::Operation;
use serde_json::value::RawValue;

use super::{CompleteRunSelection, ExportSelection, Result, RunCause};

/// The entry families of FR-1047's table of request entries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Family {
    /// `run` and its variants.
    Run,
    /// `prepare_run`, `read_clause_run_request`.
    RunReader,
    /// `compile` and its variants.
    Compile,
    /// `prepare_analyze` and the analyze entries.
    Analyze,
    /// `prove` and its native-prove/1 request.
    Prove,
    /// `native-generate/1` request and per-item target selection.
    Generate,
    /// `monitor`.
    Monitor,
    /// `run` of an export request, with its selection.
    Export(ExportSelection),
}

impl Family {
    /// Before shape admission only the command entry is known.
    #[implements("FR-287-AC-15")]
    fn operation(self) -> Operation {
        match self {
            Self::Run | Self::RunReader => Operation::Execute,
            Self::Compile => Operation::Package,
            Self::Analyze => Operation::Analyze,
            Self::Prove => Operation::Prove,
            Self::Generate => Operation::Generate,
            Self::Monitor => Operation::Monitor,
            Self::Export(_) => Operation::Export,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Run => "run",
            Self::RunReader => "run-reader",
            Self::Compile => "compile",
            Self::Analyze => "analyze",
            Self::Prove => "prove",
            Self::Generate => "generate",
            Self::Monitor => "monitor",
            Self::Export(_) => "export",
        }
    }

    /// The formats this family reads, in the table's order.
    fn formats(self) -> &'static [WireFormat] {
        match self {
            Self::Run => &[
                WireFormat::RunRequest,
                WireFormat::MonitorRequest,
                WireFormat::ReplayRequest,
            ],
            Self::RunReader => &[WireFormat::RunRequest],
            Self::Compile => &[WireFormat::CompileRequest],
            Self::Analyze => &[
                WireFormat::AnalyzeRequest,
                WireFormat::AnalyzeClosureRequest,
            ],
            Self::Prove => &[WireFormat::ProveRequest],
            Self::Generate => &[WireFormat::GenerateRequest],
            Self::Monitor => &[WireFormat::MonitorRequest],
            Self::Export(_) => &[WireFormat::RunRequest],
        }
    }

    /// The family whose reader decodes `format` into its typed request.
    fn reading(format: WireFormat) -> Self {
        match format {
            WireFormat::CompileRequest => Self::Compile,
            WireFormat::AnalyzeRequest => Self::Analyze,
            WireFormat::AnalyzeClosureRequest => Self::Analyze,
            WireFormat::ProveRequest => Self::Prove,
            WireFormat::GenerateRequest => Self::Generate,
            WireFormat::MonitorRequest => Self::Monitor,
            _ => Self::Run,
        }
    }
}

/// The request formats `request_example` knows, in FR-1047's order.
const EXAMPLE_FORMATS: [WireFormat; 8] = [
    WireFormat::RunRequest,
    WireFormat::CompileRequest,
    WireFormat::AnalyzeRequest,
    WireFormat::AnalyzeClosureRequest,
    WireFormat::ProveRequest,
    WireFormat::GenerateRequest,
    WireFormat::MonitorRequest,
    WireFormat::ReplayRequest,
];

fn join(names: impl IntoIterator<Item = &'static str>) -> String {
    names.into_iter().collect::<Vec<_>>().join(", ")
}

fn accepted(family: Family) -> Vec<&'static str> {
    family
        .formats()
        .iter()
        .map(|format| format.as_str())
        .collect()
}

fn not_read_message(family: Family, format: &str) -> String {
    format!(
        "invalid request: format {format} is not read by {name}; {name} reads {reads}",
        name = family.name(),
        reads = join(accepted(family)),
    )
}

fn missing_message(missing: &[Missing], shape: Option<&str>) -> String {
    let entries = missing
        .iter()
        .map(Missing::text)
        .collect::<Vec<_>>()
        .join(", ");
    let noun = if missing.len() == 1 {
        "member"
    } else {
        "members"
    };
    let message = format!("invalid request: missing required {noun} {entries}");
    match shape {
        Some(shape) => format!("{message}: {shape}"),
        None => message,
    }
}

/// FR-1015: the member `export` carries.
const ORDINARY_SHAPE: &str = "export reads a native-run/1 request whose request holds an export object with at least profile and obligations";
/// FR-1022: the member `export_evidence` carries.
const EVIDENCE_SHAPE: &str = "export evidence reads a native-run/1 request whose request holds an export_evidence object with package, obligation, tool and artifact, and optionally trace and export";

/// One missing entry: a required member, or a one-of group none of whose
/// members is present.
#[derive(Debug, PartialEq)]
enum Missing {
    Member(String),
    Group(Vec<String>),
}

impl Missing {
    fn text(&self) -> String {
        match self {
            Self::Member(pointer) => pointer.clone(),
            Self::Group(pointers) => pointers.join(" | "),
        }
    }

    fn detail(&self) -> serde_json::Value {
        match self {
            Self::Member(pointer) => serde_json::Value::String(pointer.clone()),
            Self::Group(pointers) => serde_json::Value::Array(
                pointers
                    .iter()
                    .cloned()
                    .map(serde_json::Value::String)
                    .collect(),
            ),
        }
    }
}

/// The value a member takes in an example, or the members of an object
/// that a reader here checks for completeness.
enum Shape {
    /// A value written as this JSON text; its members, if any, are read by
    /// the format's own reader.
    Leaf(&'static str),
    /// A string-array example whose elements are values rather than objects.
    Strings(&'static str),
    /// An object whose required members and groups are listed.
    Object(&'static [Entry]),
    /// An array of objects, each with these required members and groups.
    Objects(&'static [Entry]),
    /// An array with one concrete example object and the same required shape.
    ObjectsExample(&'static [Entry]),
    /// A value built when the example is written, because a member of it
    /// names this build; its members are read by the format's own reader.
    Built(fn() -> serde_json::Value),
}

struct Field {
    name: &'static str,
    shape: Shape,
}

enum Entry {
    /// A member the reader refuses the request for lacking.
    Required(Field),
    /// Members of which exactly one is read; the example carries the first.
    OneOf(&'static [Field]),
    /// A member in scope when present, listed by no absence.
    Optional(Field),
    /// A member the example carries and the reader requires only of some
    /// requests (a function-target replay's `invocation`): no absence lists it.
    Conditional(Field),
}

const fn required(name: &'static str, shape: Shape) -> Entry {
    Entry::Required(Field { name, shape })
}

const fn field(name: &'static str, shape: Shape) -> Field {
    Field { name, shape }
}

const SOURCE: &[Entry] = &[
    required("file", Shape::Leaf("\"program.fsl\"")),
    required("authority", Shape::Leaf("\"example\"")),
    required("identity", Shape::Leaf("\"example:program\"")),
    required("document", Shape::Leaf("\"Program\"")),
    required("formal_revision", Shape::Leaf("1")),
];

const PROGRAM: &[Entry] = &[required("source", Shape::Object(SOURCE))];

const MODEL: &[Entry] = &[
    required("format", Shape::Leaf("\"semantic-ir/2.0.0\"")),
    required("source", Shape::Object(SOURCE)),
];

const EVIDENCE_PROGRAM_SOURCE: &[Entry] = &[
    required("file", Shape::Leaf("\"unit.native\"")),
    required("authority", Shape::Leaf("\"export-contracts\"")),
    required("identity", Shape::Leaf("\"contracts:counter\"")),
    required("document", Shape::Leaf("\"Counter\"")),
    required("formal_revision", Shape::Leaf("1")),
];

const EVIDENCE_PROGRAM: &[Entry] = &[required("source", Shape::Object(EVIDENCE_PROGRAM_SOURCE))];

const EVIDENCE_MODEL_SOURCE: &[Entry] = &[
    required("file", Shape::Leaf("\"counter.json\"")),
    required("authority", Shape::Leaf("\"contracts\"")),
    required("identity", Shape::Leaf("\"counter-reference\"")),
    required("document", Shape::Leaf("\"CounterInput\"")),
    required("formal_revision", Shape::Leaf("1")),
];

const EVIDENCE_MODEL: &[Entry] = &[
    required("format", Shape::Leaf("\"semantic-ir/2.0.0\"")),
    required("source", Shape::Object(EVIDENCE_MODEL_SOURCE)),
];

const LIBRARY: &[Entry] = &[
    required("identity", Shape::Leaf("\"example:library\"")),
    required("source", Shape::Object(SOURCE)),
];

const CALL: &[Entry] = &[
    required("function", Shape::Leaf("\"main\"")),
    required("arguments", Shape::Leaf("[]")),
];

const PACKAGE_FILE: &str = "{\"file\":\"package.json\"}";

/// `models`: required where the reading requires it, an array of entries.
const fn models() -> Entry {
    required("models", Shape::Objects(MODEL))
}

/// `libraries`: in scope where a document carries it.
const fn libraries() -> Entry {
    Entry::Optional(field("libraries", Shape::Objects(LIBRARY)))
}

const PROGRAM_OR_PACKAGE: Entry = Entry::OneOf(&[
    field("program", Shape::Object(PROGRAM)),
    field("package", Shape::Leaf(PACKAGE_FILE)),
]);

/// The run reading's run members: its `call` / `clause` / `items` group.
const RUN_MEMBERS: &[Field] = &[
    field("call", Shape::Object(CALL)),
    field("clause", Shape::Leaf("{}")),
    field("items", Shape::Leaf("{}")),
];

const RUN: &[Entry] = &[
    models(),
    PROGRAM_OR_PACKAGE,
    Entry::OneOf(RUN_MEMBERS),
    libraries(),
];

/// A run request carrying a member that selects another reading of
/// `native-run/1` lacks no `call` / `clause` / `items` group (FR-1047).
const RUN_SELECTED: &[Entry] = &[models(), PROGRAM_OR_PACKAGE, libraries()];

/// The members that select another reading of `native-run/1` than a call
/// (the export members have their own shapes below).
const SELECTORS: [&str; 5] = [
    "tl_lowering",
    "synthesis",
    "verification_plan",
    "model_based_test",
    "refinement_transfer",
];

fn has_non_call_selector(request: &BTreeMap<String, &RawValue>) -> bool {
    SELECTORS
        .into_iter()
        .chain(["items", "clause", "export", "export_evidence"])
        .any(|name| request.contains_key(name))
}

fn has_extraction(request: &BTreeMap<String, &RawValue>) -> bool {
    request
        .get("program")
        .and_then(|program| object(program))
        .is_some_and(|program| program.contains_key("extraction"))
}

/// Whether these same request bytes can enter the stopped call's item path.
/// Competing routes never get a fresh admission handle.
pub(super) fn requires_call_items(bytes: &[u8]) -> bool {
    let Ok(Some(members)) = super::wire::RequestMembers::read(bytes) else {
        return false;
    };
    if !members.has_format(WireFormat::RunRequest)
        || members.envelope.contains_key("argv")
        || has_non_call_selector(&members.request)
        || has_extraction(&members.request)
    {
        return false;
    }
    members
        .request
        .get("call")
        .and_then(|call| object(call))
        .is_some_and(|call| call.contains_key("requirements"))
}

/// Only a source call can reach the compiled execution seam. Check the
/// selector before any special reader can start work or open a dependency.
#[implements("FR-296-AC-5", "FR-296-AC-8", "FR-1047-AC-10")]
pub(super) fn require_source_call(
    backend: fsl_replay::ExecutionBackendChoice,
    bytes: &[u8],
) -> Result<()> {
    type Members<'a> = BTreeMap<String, &'a RawValue>;
    let document: Members<'_> = serde_json::from_slice(bytes)?;
    if document.contains_key("argv") {
        return super::require_interpreter(Some(backend));
    }
    let super::Object(envelope): super::Object<super::wire::Envelope<'_>> =
        serde_json::from_slice(bytes)?;
    if envelope.format != WireFormat::RunRequest.as_str() {
        return super::require_interpreter(Some(backend));
    }
    let request: Members<'_> = serde_json::from_str(envelope.request.get())?;
    if has_non_call_selector(&request) || has_extraction(&request) {
        return super::require_interpreter(Some(backend));
    }
    // Member presence alone admits nulls and bypasses the run reader's
    // ordered missing-selector errors. Decode before registering providers.
    let (selection, _) =
        super::read_run_selection(bytes, &super::RequestOverrides::default(), backend)?;
    if selection.package.is_some() || selection.call.is_none() {
        return super::require_interpreter(Some(backend));
    }
    super::required_program(&selection)?;
    Ok(())
}

const EXPORT: &[Entry] = &[
    PROGRAM_OR_PACKAGE,
    required(
        "export",
        Shape::Leaf("{\"obligations\":[\"Obligation\"],\"profile\":\"filament.output.tla2/v1\"}"),
    ),
    libraries(),
];

const EXPORT_EVIDENCE: &[Entry] = &[
    required("models", Shape::ObjectsExample(EVIDENCE_MODEL)),
    required("program", Shape::Object(EVIDENCE_PROGRAM)),
    required("export_evidence", Shape::Built(evidence_member)),
];

/// FR-1047-AC-7: the evidence example's `export_evidence` member. Its
/// `package` names the generator the way the export does, so it equals the
/// package this build re-derives from the example's program.
#[implements("FR-1047-AC-7")]
fn evidence_member() -> serde_json::Value {
    let application = fsl_replay::Application::BUILD;
    serde_json::json!({
        "artifact": "bounded.cfg",
        "obligation": "Bounded",
        "package": {
            "generator": {
                "identity": application.name,
                "version": application.version,
            },
            "limits": {
                "export.nodes": 100_000,
                "export.output_bytes": 16_777_216,
                "export.steps": 16_777_216,
            },
            "source_package": {"identity": "contracts:counter", "version": "1"},
            "target_profile": "filament.output.tla2/v1",
        },
        "tool": "tlc",
    })
}

const COMPILE: &[Entry] = &[
    required("program", Shape::Object(PROGRAM)),
    Entry::Optional(field("models", Shape::Objects(MODEL))),
    libraries(),
];

const ANALYZE: &[Entry] = &[
    Entry::OneOf(&[
        field("program", Shape::Object(PROGRAM)),
        field("package", Shape::Leaf("{\"directory\":\"package\"}")),
    ]),
    Entry::Optional(field("models", Shape::Objects(MODEL))),
    libraries(),
];

const CLOSURE_ARTIFACT: &[Entry] = &[required("file", Shape::Leaf("\"closure.json\""))];

const CLOSURE_LIMITS: &[Entry] = &[
    Entry::Optional(field("input_bytes", Shape::Leaf("8388608"))),
    Entry::Optional(field("check_states", Shape::Leaf("100000"))),
    Entry::Optional(field("check_transitions", Shape::Leaf("1000000"))),
];

const CLOSURE: &[Entry] = &[
    required("mode", Shape::Leaf("\"emit\"")),
    required("artifact", Shape::Object(CLOSURE_ARTIFACT)),
    required("checker", Shape::Leaf("\"ordinary\"")),
    Entry::Optional(field("check_limits", Shape::Object(CLOSURE_LIMITS))),
];

const PROVE_ITEM: &[Entry] = &[required("claim", Shape::Leaf("\"ClaimName\""))];

const PROVE: &[Entry] = &[
    PROGRAM_OR_PACKAGE,
    required("items", Shape::ObjectsExample(PROVE_ITEM)),
];

const GENERATE_ITEM: &[Entry] = &[
    required("claim", Shape::Leaf("\"ClaimName\"")),
    required("kind", Shape::Leaf("\"temporal-satisfaction\"")),
    required("target", Shape::Leaf("\"proof-harness\"")),
    Entry::Optional(field("backend", Shape::Leaf("\"en-1\""))),
    Entry::Optional(field("required", Shape::Leaf("true"))),
];

const EXTENSION: &[Entry] = &[
    required("authority", Shape::Leaf("\"test\"")),
    required("identity", Shape::Leaf("\"extension\"")),
    required("file", Shape::Leaf("\"extension.json\"")),
    Entry::Optional(field(
        "depends_on",
        Shape::Objects(&[
            required("authority", Shape::Leaf("\"test\"")),
            required("identity", Shape::Leaf("\"base-extension\"")),
        ]),
    )),
    Entry::Optional(field("capabilities", Shape::Strings("\"capability\""))),
];

const GENERATE: &[Entry] = &[
    PROGRAM_OR_PACKAGE,
    Entry::Optional(field("models", Shape::Objects(MODEL))),
    libraries(),
    required("items", Shape::ObjectsExample(GENERATE_ITEM)),
    Entry::Optional(field("extensions", Shape::Objects(EXTENSION))),
    Entry::Optional(field(
        "kani",
        Shape::Object(&[
            required("memory_bytes", Shape::Leaf("1048576")),
            required("wall_clock_ms", Shape::Leaf("0")),
            required("subject_path", Shape::Leaf("\"crate::subject\"")),
            required("unwind", Shape::Leaf("1")),
        ]),
    )),
];

const CLAUSE: &[Entry] = &[required("name", Shape::Leaf("\"Clause\""))];

const MONITOR: &[Entry] = &[
    models(),
    required("program", Shape::Object(PROGRAM)),
    required("clauses", Shape::Objects(CLAUSE)),
    required(
        "trace",
        Shape::Object(&[required("kind", Shape::Leaf("\"finite\""))]),
    ),
    libraries(),
];

/// A run entry runs a monitor request's `records` file (FR-644).
const MONITOR_RUN: &[Entry] = &[
    models(),
    required("program", Shape::Object(PROGRAM)),
    required("clauses", Shape::Objects(CLAUSE)),
    required(
        "trace",
        Shape::Object(&[required("kind", Shape::Leaf("\"finite\""))]),
    ),
    required("records", Shape::Leaf("\"records.jsonl\"")),
    libraries(),
];

/// The `protocol` member: the protocol's name and the FR-896 `recording`
/// selection the stream is assessed under. `assessed_root` and
/// `execution_instance` are read as FR-896 reads them: a missing root
/// settles the item declined, so no absence lists it.
const PROTOCOL: &[Entry] = &[
    required("name", Shape::Leaf("\"Flow\"")),
    required(
        "recording",
        Shape::Leaf("{\"authority\":\"example\",\"identity\":\"recording\"}"),
    ),
];

/// A monitor request that selects a `protocol` (FR-644 "Protocol obligations")
/// reads it in place of `clauses` and `trace`.
const MONITOR_PROTOCOL: &[Entry] = &[
    models(),
    required("program", Shape::Object(PROGRAM)),
    required("protocol", Shape::Object(PROTOCOL)),
    libraries(),
];

/// The run entry's protocol form adds the `records` file.
const MONITOR_RUN_PROTOCOL: &[Entry] = &[
    models(),
    required("program", Shape::Object(PROGRAM)),
    required("protocol", Shape::Object(PROTOCOL)),
    required("records", Shape::Leaf("\"records.jsonl\"")),
    libraries(),
];

/// The members of FSpec FR-336's replay request, in the reader's order
/// ([`crate::replay_request::MEMBERS`]).
const REPLAY: &[Entry] = &[
    required(crate::replay_request::MEMBERS[0], Shape::Leaf("[]")),
    required(crate::replay_request::MEMBERS[1], Shape::Leaf(NODE_PACKAGE)),
    required(crate::replay_request::MEMBERS[2], Shape::Leaf("[]")),
    required(
        crate::replay_request::MEMBERS[3],
        Shape::Leaf(REPLAY_TARGET),
    ),
    required(crate::replay_request::MEMBERS[4], Shape::Leaf(SOURCE_INPUT)),
    required(
        crate::replay_request::MEMBERS[5],
        Shape::Leaf(NODE_OBLIGATION),
    ),
    required(crate::replay_request::MEMBERS[6], Shape::Leaf("\"fsl\"")),
    required(crate::replay_request::MEMBERS[7], Shape::Leaf("[]")),
    required(crate::replay_request::MEMBERS[8], Shape::Leaf("{}")),
    required(crate::replay_request::MEMBERS[9], Shape::Leaf("{}")),
    required(crate::replay_request::MEMBERS[10], Shape::Leaf("null")),
    required(crate::replay_request::MEMBERS[11], Shape::Leaf("null")),
    required(crate::replay_request::MEMBERS[12], Shape::Leaf("[]")),
    required(
        crate::replay_request::MEMBERS[13],
        Shape::Leaf(
            "[{\"authority\":\"example\",\"bytes_path\":\"entry.fsl\",\"identity\":\"entry\"},{\"authority\":\"example\",\"bytes_path\":\"source-invocation.json\",\"identity\":\"replay-example-invocation\"},{\"authority\":\"example\",\"bytes_path\":\"source-pre.json\",\"identity\":\"replay-example-pre\"}]",
        ),
    ),
    // A function target replayed from an input names the invocation it replays.
    Entry::Conditional(field("invocation", Shape::Leaf(REPLAY_INVOCATION))),
    Entry::Conditional(field(
        "observation",
        Shape::Leaf("{\"authority\":\"example\",\"identity\":\"replay-example-pre\"}"),
    )),
];

fn export_shape(selection: ExportSelection) -> &'static [Entry] {
    match selection {
        ExportSelection::Ordinary => EXPORT,
        ExportSelection::Evidence => EXPORT_EVIDENCE,
    }
}

/// The run reading of a request: a member selecting another reading of
/// `native-run/1` than a call lacks no `call` / `clause` / `items` group.
fn run_shape(request: &BTreeMap<String, &RawValue>) -> &'static [Entry] {
    if SELECTORS.iter().any(|name| request.contains_key(*name)) {
        RUN_SELECTED
    } else {
        RUN
    }
}

/// The request shape `family` reads a document of `format` under.
/// `request` is the document's request members.
fn shape(
    family: Family,
    format: WireFormat,
    request: &BTreeMap<String, &RawValue>,
) -> &'static [Entry] {
    match (format, family) {
        (WireFormat::RunRequest, Family::Export(selection)) => export_shape(selection),
        (WireFormat::RunRequest, Family::RunReader) => run_shape(request),
        (WireFormat::RunRequest, _) => {
            if request.contains_key("export_evidence") {
                EXPORT_EVIDENCE
            } else if request.contains_key("export") {
                EXPORT
            } else {
                run_shape(request)
            }
        }
        (WireFormat::CompileRequest, _) => COMPILE,
        (WireFormat::AnalyzeRequest, _) => ANALYZE,
        (WireFormat::AnalyzeClosureRequest, _) => ANALYZE,
        (WireFormat::ProveRequest, _) => PROVE,
        (WireFormat::GenerateRequest, _) => GENERATE,
        (WireFormat::MonitorRequest, Family::Monitor) if request.contains_key("protocol") => {
            MONITOR_PROTOCOL
        }
        (WireFormat::MonitorRequest, Family::Monitor) => MONITOR,
        (WireFormat::MonitorRequest, _) if request.contains_key("protocol") => MONITOR_RUN_PROTOCOL,
        (WireFormat::MonitorRequest, _) => MONITOR_RUN,
        _ => REPLAY,
    }
}

fn object(raw: &RawValue) -> Option<BTreeMap<String, &RawValue>> {
    serde_json::from_str(raw.get()).ok()
}

/// RFC 6901: a member name as one pointer segment.
fn token(name: &str) -> String {
    name.replace('~', "~0").replace('/', "~1")
}

#[implements("FR-1047-AC-7")]
fn descend(field: &Field, raw: &RawValue, base: &str, out: &mut Vec<Missing>) {
    let base = format!("{base}/{}", token(field.name));
    match field.shape {
        Shape::Leaf(_) | Shape::Strings(_) | Shape::Built(_) => {}
        Shape::Object(entries) => {
            if let Some(members) = object(raw) {
                collect(entries, &members, &base, out);
            }
        }
        Shape::Objects(entries) | Shape::ObjectsExample(entries) => {
            if let Ok(items) = serde_json::from_str::<Vec<&RawValue>>(raw.get()) {
                for (index, item) in items.into_iter().enumerate() {
                    if let Some(members) = object(item) {
                        collect(entries, &members, &format!("{base}/{index}"), out);
                    }
                }
            }
        }
    }
}

/// Every missing entry of `entries` in `members`, in member order, at every
/// depth of the in-scope objects `members` holds.
fn collect(
    entries: &[Entry],
    members: &BTreeMap<String, &RawValue>,
    base: &str,
    out: &mut Vec<Missing>,
) {
    for entry in entries {
        match entry {
            Entry::Required(field) => match members.get(field.name) {
                None => out.push(Missing::Member(format!("{base}/{}", token(field.name)))),
                Some(raw) => descend(field, raw, base, out),
            },
            Entry::Optional(field) | Entry::Conditional(field) => {
                if let Some(raw) = members.get(field.name) {
                    descend(field, raw, base, out);
                }
            }
            Entry::OneOf(fields) => {
                let present: Vec<&Field> = fields
                    .iter()
                    .filter(|field| members.contains_key(field.name))
                    .collect();
                if present.is_empty() {
                    out.push(Missing::Group(
                        fields
                            .iter()
                            .map(|field| format!("{base}/{}", token(field.name)))
                            .collect(),
                    ));
                }
                for field in present {
                    if let Some(raw) = members.get(field.name) {
                        descend(field, raw, base, out);
                    }
                }
            }
        }
    }
}

/// FR-1047: refuse a request document whose format `family` does not read,
/// and one that lacks required members, naming all of them, before any file
/// the request names is read. A document that is not JSON, and every other
/// defect, stays with the reader that owns it.
#[implements("FR-287-AC-15")]
pub(super) fn admit(family: Family, bytes: &[u8]) -> Result<Operation> {
    let entry = family.operation();
    let Ok(document) = serde_json::from_slice::<BTreeMap<String, &RawValue>>(bytes) else {
        return Ok(entry);
    };
    // An `argv` document is an argument document (FR-561, FR-661), not a
    // request envelope.
    if document.contains_key("argv") {
        return Ok(entry);
    }
    let Some(format) = document.get("format") else {
        let mut absent = vec![Missing::Member("/format".to_owned())];
        if !document.contains_key("request") {
            absent.push(Missing::Member("/request".to_owned()));
        }
        if envelope_defect(&document, bytes, false, false) {
            return Ok(entry);
        }
        return Err(missing_members(&absent, None));
    };
    // A string `format` is checked before `request`.
    let Ok(format) = serde_json::from_str::<String>(format.get()) else {
        return Ok(entry);
    };
    let Some(format) = family
        .formats()
        .iter()
        .copied()
        .find(|known| known.as_str() == format)
    else {
        return Err(RunCause::FormatNotRead {
            message: not_read_message(family, &format),
            accepted: accepted(family),
        });
    };
    let whole_document = matches!(
        format,
        WireFormat::RunRequest | WireFormat::ReplayRequest | WireFormat::GenerateRequest
    );
    let has_closure = format == WireFormat::AnalyzeClosureRequest;
    let Some(request) = document.get("request") else {
        if envelope_defect(&document, bytes, whole_document, has_closure)
            || closure_defect(&document, format)
        {
            return Ok(entry);
        }
        let mut missing = vec![Missing::Member("/request".to_owned())];
        if has_closure {
            collect_closure_missing(&document, &mut missing);
        }
        return Err(missing_members(&missing, None));
    };
    let Some(request) = object(request) else {
        return Ok(entry);
    };
    let mut missing = Vec::new();
    collect(
        shape(family, format, &request),
        &request,
        "/request",
        &mut missing,
    );
    if has_closure {
        collect_closure_missing(&document, &mut missing);
    }
    if family == Family::Prove && format == WireFormat::ProveRequest {
        validate_prove(&request)?;
    }
    if missing.is_empty() {
        // Bind the route using the admitted members already in hand. No
        // reader of the error needs the request file or native result JSON.
        return Ok(match (family, format) {
            (Family::Run, WireFormat::MonitorRequest) => Operation::Monitor,
            (Family::Run, WireFormat::ReplayRequest) => Operation::Replay,
            (Family::Run, WireFormat::RunRequest)
                if request.contains_key("export") || request.contains_key("export_evidence") =>
            {
                Operation::Export
            }
            (Family::Run | Family::RunReader, WireFormat::RunRequest)
                if request.contains_key("clause") =>
            {
                Operation::Monitor
            }
            _ => entry,
        });
    }
    // FR-1047 "A selected source with no run member": the typed reader's own
    // refusals come first, and it then gives [`no_run_member`].
    if missing == [run_group()]
        && request.contains_key("program") != request.contains_key("package")
    {
        return Ok(entry);
    }
    let selected = match family {
        Family::Export(ExportSelection::Ordinary) => Some(("/request/export", ORDINARY_SHAPE)),
        Family::Export(ExportSelection::Evidence) => {
            Some(("/request/export_evidence", EVIDENCE_SHAPE))
        }
        _ => None,
    };
    let sentence = selected.and_then(|(pointer, sentence)| {
        missing
            .iter()
            .any(|entry| matches!(entry, Missing::Member(found) if found == pointer))
            .then_some(sentence)
    });
    // An unknown, wrong-kind or repeated member is refused for that defect
    // by the reader that owns it, ahead of any missing member.
    if envelope_defect(&document, bytes, whole_document, has_closure)
        || closure_defect(&document, format)
        || another_defect(family, format, &request, sentence.is_some())
    {
        return Ok(entry);
    }
    Err(missing_members(&missing, sentence))
}

/// Add the wrapper's missing members without decoding or rewriting its inner
/// analyze request. Type and unknown-member defects remain with the wrapper
/// reader, which reports those at their owning member.
fn collect_closure_missing(document: &BTreeMap<String, &RawValue>, missing: &mut Vec<Missing>) {
    let Some(raw) = document.get("closure") else {
        missing.push(Missing::Member("/closure".to_owned()));
        return;
    };
    if let Some(closure) = object(raw) {
        collect(CLOSURE, &closure, "/closure", missing);
    }
}

/// Whether the selected closure wrapper has a defect owned by its typed
/// closure reader rather than by missing-member admission.
fn closure_defect(document: &BTreeMap<String, &RawValue>, format: WireFormat) -> bool {
    if format != WireFormat::AnalyzeClosureRequest {
        return false;
    }
    let Some(raw) = document.get("closure") else {
        return false;
    };
    serde_json::from_str::<fsl_foundation::serde_object::Object<wire::AnalyzeClosure>>(raw.get())
        .err()
        .is_some_and(|error| !is_missing_member(&error))
}

/// FSpec FR-833 members that the shared analyze request does not carry.
/// These are rejected before source or package files are read.
#[implements("FSpec-FR-833-AC-3", "FSpec-FR-833-AC-4", "FSpec-FR-833-AC-5")]
fn validate_prove(request: &BTreeMap<String, &RawValue>) -> Result<()> {
    let invalid = |member: String, reason: &str| RunCause::ProveRequest {
        member,
        reason: reason.to_owned(),
    };
    if request.contains_key("program") && request.contains_key("package") {
        return Err(invalid(
            "/request/package".to_owned(),
            "prove requires exactly one of program or package",
        ));
    }
    let Some(items) = request.get("items") else {
        return Err(invalid(
            "/request/items".to_owned(),
            "prove requires a non-empty items array",
        ));
    };
    let Ok(items) = serde_json::from_str::<Vec<&RawValue>>(items.get()) else {
        return Err(invalid(
            "/request/items".to_owned(),
            "prove items must be an array",
        ));
    };
    if items.is_empty() {
        return Err(invalid(
            "/request/items".to_owned(),
            "prove requires a non-empty items array",
        ));
    }
    for field in ["request_index", "extent", "candidates"] {
        if request.contains_key(field) {
            return Err(invalid(
                format!("/request/{field}"),
                "candidate selection is produced by the native prove lifecycle",
            ));
        }
    }
    for (index, raw) in items.into_iter().enumerate() {
        let Some(item) = object(raw) else {
            continue; // The typed request reader owns this malformed item.
        };
        if item.contains_key("simulation")
            || item
                .get("kind")
                .is_some_and(|kind| kind.get() == "\"simulation\"")
        {
            return Err(invalid(
                format!("/request/items/{index}/kind"),
                "prove items select claims, not simulations",
            ));
        }
        for field in ["request_index", "extent", "candidates"] {
            if item.contains_key(field) {
                return Err(invalid(
                    format!("/request/items/{index}/{field}"),
                    "candidate selection is produced by the native prove lifecycle",
                ));
            }
        }
    }
    Ok(())
}

/// Whether the envelope carries a member beyond `format` and `request`, or
/// the envelope or its `request` object repeats a member name. A repeat
/// deeper in the document belongs to the reader of that subtree, except
/// that the run and replay readers keep some members as plain JSON values
/// that drop a repeat, so `whole_document` checks every object.
fn envelope_defect(
    document: &BTreeMap<String, &RawValue>,
    bytes: &[u8],
    whole_document: bool,
    allow_closure: bool,
) -> bool {
    document.keys().any(|name| {
        !matches!(name.as_str(), "format" | "request") && !(allow_closure && name == "closure")
    }) || (whole_document && fsl_foundation::unique_json::read(bytes).is_err())
        || repeats_a_name(bytes)
        || document
            .get("request")
            .is_some_and(|request| repeats_a_name(request.get().as_bytes()))
        || (allow_closure
            && document
                .get("closure")
                .is_some_and(|closure| repeats_a_name(closure.get().as_bytes())))
}

/// Whether the JSON object in `bytes` repeats a member name at its own level.
fn repeats_a_name(bytes: &[u8]) -> bool {
    struct Names(Vec<String>);
    impl<'de> serde::Deserialize<'de> for Names {
        fn deserialize<D: serde::Deserializer<'de>>(
            decoder: D,
        ) -> std::result::Result<Self, D::Error> {
            struct Visitor;
            impl<'de> serde::de::Visitor<'de> for Visitor {
                type Value = Names;
                fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                    f.write_str("an object")
                }
                fn visit_map<A: serde::de::MapAccess<'de>>(
                    self,
                    mut map: A,
                ) -> std::result::Result<Names, A::Error> {
                    let mut names = Vec::new();
                    while let Some((name, _)) = map.next_entry::<String, &'de RawValue>()? {
                        names.push(name);
                    }
                    Ok(Names(names))
                }
            }
            decoder.deserialize_map(Visitor)
        }
    }
    let Ok(Names(mut names)) = serde_json::from_slice(bytes) else {
        return false;
    };
    let total = names.len();
    names.sort();
    names.dedup();
    names.len() != total
}

/// Whether the request's typed reader refuses it for a defect other than a
/// missing member (an unknown member or a wrong kind): that refusal belongs
/// to the reader, not to this requirement.
#[implements("FR-1047-AC-17")]
fn another_defect(
    family: Family,
    format: WireFormat,
    request: &BTreeMap<String, &RawValue>,
    lacks_export_member: bool,
) -> bool {
    reading_error(family, format, request, lacks_export_member)
        .is_some_and(|error| !is_missing_member(&error))
}

/// What the typed reader of `family` and `format` says of `request`. An
/// export entry's selected member is not its to read. A request that lacks
/// it has a defect only in a member that [`member_defect`] refuses.
#[implements("FR-1047-AC-17")]
fn reading_error(
    family: Family,
    format: WireFormat,
    request: &BTreeMap<String, &RawValue>,
    lacks_export_member: bool,
) -> Option<serde_json::Error> {
    use super::wire;
    use fsl_foundation::serde_object::Object;
    let mut members = request.clone();
    if matches!(family, Family::Export(_)) {
        members.remove("export");
        members.remove("export_evidence");
    }
    let text = serde_json::to_string(&members).ok()?;
    let run = || serde_json::from_str::<Object<wire::Request>>(&text).err();
    let compile = || serde_json::from_str::<Object<wire::CompileRequest>>(&text).err();
    match (format, family) {
        (WireFormat::RunRequest, Family::Export(selection)) if lacks_export_member => members
            .iter()
            .find_map(|(name, value)| member_defect(name, value))
            .map(|error| export_unknown_member(selection, error)),
        (WireFormat::RunRequest, Family::Export(_)) if members.contains_key("package") => run(),
        (WireFormat::RunRequest, Family::Export(_)) => compile(),
        (WireFormat::RunRequest, _) => run(),
        (WireFormat::CompileRequest, _) => compile(),
        (WireFormat::AnalyzeRequest | WireFormat::AnalyzeClosureRequest, _) => {
            serde_json::from_str::<Object<wire::AnalyzeRequest>>(&text).err()
        }
        (WireFormat::ProveRequest, _) => {
            serde_json::from_str::<Object<wire::AnalyzeRequest>>(&text).err()
        }
        (WireFormat::GenerateRequest, _) => {
            serde_json::from_str::<Object<wire::GenerateRequestWire>>(&text).err()
        }
        (WireFormat::MonitorRequest, _) => {
            serde_json::from_str::<Object<wire::MonitorRequest>>(&text).err()
        }
        _ => None,
    }
}

/// The refusal of one member that neither the run reading nor the export
/// entry's compile reading admits. Each reads the member alone, so that a
/// member only the other reading carries cannot hide it.
#[implements("FR-1047-AC-17")]
fn member_defect(name: &str, value: &RawValue) -> Option<serde_json::Error> {
    use super::wire;
    use fsl_foundation::serde_object::Object;
    let text = serde_json::to_string(&BTreeMap::from([(name, value)])).ok()?;
    let refusal = |error: serde_json::Error| (!is_missing_member(&error)).then_some(error);
    let run = serde_json::from_str::<Object<wire::Request>>(&text)
        .err()
        .and_then(refusal)?;
    let compile = serde_json::from_str::<Object<wire::CompileRequest>>(&text)
        .err()
        .and_then(refusal)?;
    // A bad value of a member only the compile reading carries is that
    // reading's to describe.
    if is_unknown_member(&run, name) && !is_unknown_member(&compile, name) {
        Some(compile)
    } else {
        Some(run)
    }
}

/// Serde's derived readers report a member they do not carry as
/// ``unknown field `name` ``.
#[ix_trace_rs::string_edge]
fn is_unknown_member(error: &serde_json::Error, name: &str) -> bool {
    error
        .to_string()
        .starts_with(&format!("unknown field `{name}`"))
}

/// FR-1047-AC-17: the refusal of a request that lacks the selected export
/// member and that [`admit`] left to its own defect. `None` when the envelope
/// itself cannot be read this way.
#[implements("FR-1047-AC-17")]
pub(super) fn lacking_export_member_defect(
    selection: ExportSelection,
    bytes: &[u8],
) -> Option<RunCause> {
    let document: BTreeMap<String, &RawValue> = serde_json::from_slice(bytes).ok()?;
    let request = object(document.get("request")?)?;
    reading_error(
        Family::Export(selection),
        WireFormat::RunRequest,
        &request,
        true,
    )
    .map(RunCause::Json)
}

/// The member an export entry selects: `export` or `export_evidence`.
fn selected_member(selection: ExportSelection) -> &'static str {
    match selection {
        ExportSelection::Ordinary => "export",
        ExportSelection::Evidence => "export_evidence",
    }
}

/// An unknown member of an export request: the reader's refusal, which lists
/// the members of the request the export is read as, followed by the export
/// member that reader does not list. Any other refusal is returned unchanged.
#[ix_trace_rs::string_edge]
fn export_unknown_member(
    selection: ExportSelection,
    error: serde_json::Error,
) -> serde_json::Error {
    if !error.to_string().starts_with("unknown field `") {
        return error;
    }
    <serde_json::Error as serde::de::Error>::custom(format!(
        "{error}; an export request also reads `{}`",
        selected_member(selection)
    ))
}

/// [`export_unknown_member`] over a typed reader's refusal.
pub(super) fn export_reader_refusal(selection: ExportSelection, cause: RunCause) -> RunCause {
    match cause {
        RunCause::Json(error) => RunCause::Json(export_unknown_member(selection, error)),
        other => other,
    }
}

/// Serde's derived readers report an absent required member as
/// ``missing field `name` ``; every other error is another defect.
#[ix_trace_rs::string_edge]
fn is_missing_member(error: &serde_json::Error) -> bool {
    error.classify() == serde_json::error::Category::Data
        && error.to_string().starts_with("missing field `")
}

fn missing_members(missing: &[Missing], shape: Option<&str>) -> RunCause {
    RunCause::MissingMembers {
        message: missing_message(missing, shape),
        missing: missing.iter().map(Missing::detail).collect(),
    }
}

/// The missing entry of a request that carries none of [`RUN_MEMBERS`].
fn run_group() -> Missing {
    Missing::Group(
        RUN_MEMBERS
            .iter()
            .map(|field| format!("/request/{}", token(field.name)))
            .collect(),
    )
}

/// FR-1047-AC-10, FR-100-AC-25: the refusal of a request that selects a
/// source and no run member: the run group as its one missing entry, under
/// FR-100's message.
pub(super) fn no_run_member() -> RunCause {
    RunCause::MissingMembers {
        message: RunCause::CompleteRunSelection(CompleteRunSelection::NoCall).to_string(),
        missing: vec![run_group().detail()],
    }
}

/// The refusal of a reader handed a document whose format is not its own.
pub(super) fn not_read(expected: WireFormat, format: &str) -> RunCause {
    let family = Family::reading(expected);
    RunCause::FormatNotRead {
        message: not_read_message(family, format),
        accepted: accepted(family),
    }
}

/// Why [`request_example`] returned no document.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum RequestExampleError {
    /// The format is not one of the catalogued request formats.
    #[error(
        "unknown request format {format}; request formats are {}",
        .known.join(", ")
    )]
    UnknownFormat {
        /// The format asked for.
        format: String,
        /// The request formats, in FR-1047's order.
        known: Vec<&'static str>,
    },
    /// An export selection was given for a format other than `native-run/1`.
    #[error("an export selection reads native-run/1, not {format}")]
    SelectionNeedsRunFormat {
        /// The format asked for.
        format: String,
    },
}

impl RequestExampleError {
    /// The catalogued code of this refusal: `invalid-request`.
    pub fn code(&self) -> Code {
        Code::InvalidRequest
    }
}

fn indent(depth: usize) -> String {
    "  ".repeat(depth)
}

#[implements("FR-1047-AC-7")]
fn write_object(entries: &[Entry], depth: usize, out: &mut String) {
    out.push_str("{\n");
    let fields: Vec<&Field> = entries
        .iter()
        .filter_map(|entry| match entry {
            Entry::Required(field) | Entry::Conditional(field) => Some(field),
            Entry::OneOf(fields) => fields.first(),
            Entry::Optional(_) => None,
        })
        .collect();
    for (index, field) in fields.iter().enumerate() {
        out.push_str(&indent(depth + 1));
        out.push_str(&format!("\"{}\": ", field.name));
        match field.shape {
            Shape::Object(inner) => write_object(inner, depth + 1, out),
            Shape::Objects(_) => out.push_str("[]"),
            Shape::ObjectsExample(entries) => {
                out.push_str("[\n");
                out.push_str(&indent(depth + 2));
                write_object(entries, depth + 2, out);
                out.push('\n');
                out.push_str(&indent(depth + 1));
                out.push(']');
            }
            Shape::Leaf(text) => {
                let value: serde_json::Value =
                    serde_json::from_str(text).expect("a request example leaf is valid JSON text");
                let pretty = serde_json::to_string_pretty(&value).expect("a JSON value serializes");
                out.push_str(&pretty.replace('\n', &format!("\n{}", indent(depth + 1))));
            }
            Shape::Built(build) => {
                let pretty =
                    serde_json::to_string_pretty(&build()).expect("a JSON value serializes");
                out.push_str(&pretty.replace('\n', &format!("\n{}", indent(depth + 1))));
            }
            Shape::Strings(text) => {
                let value: serde_json::Value = serde_json::from_str(text)
                    .expect("a request example string is valid JSON text");
                let pretty = serde_json::to_string_pretty(&vec![value])
                    .expect("a JSON string array serializes");
                out.push_str(&pretty.replace('\n', &format!("\n{}", indent(depth + 1))));
            }
        }
        out.push_str(if index + 1 == fields.len() {
            "\n"
        } else {
            ",\n"
        });
    }
    out.push_str(&indent(depth));
    out.push('}');
}

/// FR-1047: the minimal valid request document of `format`, or of its export
/// reading under `selection`.
///
/// # Errors
///
/// [`RequestExampleError::UnknownFormat`] for a format that is no request
/// format; [`RequestExampleError::SelectionNeedsRunFormat`] for a selection
/// with any format but `native-run/1`.
pub fn request_example(
    format: &str,
    selection: Option<ExportSelection>,
) -> std::result::Result<String, RequestExampleError> {
    let Some(known) = EXAMPLE_FORMATS
        .iter()
        .copied()
        .find(|known| known.as_str() == format)
    else {
        return Err(RequestExampleError::UnknownFormat {
            format: format.to_owned(),
            known: EXAMPLE_FORMATS.iter().map(|known| known.as_str()).collect(),
        });
    };
    let entries = match (known, selection) {
        (WireFormat::RunRequest, Some(selection)) => export_shape(selection),
        (_, Some(_)) => {
            return Err(RequestExampleError::SelectionNeedsRunFormat {
                format: format.to_owned(),
            })
        }
        (WireFormat::RunRequest, None) => RUN,
        (WireFormat::CompileRequest, None) => COMPILE,
        (WireFormat::AnalyzeRequest, None) => ANALYZE,
        (WireFormat::AnalyzeClosureRequest, None) => ANALYZE,
        (WireFormat::ProveRequest, None) => PROVE,
        (WireFormat::GenerateRequest, None) => GENERATE,
        (WireFormat::MonitorRequest, None) => MONITOR,
        (_, None) => REPLAY,
    };
    let mut out = format!("{{\n  \"format\": \"{}\",\n  \"request\": ", known.as_str());
    write_object(entries, 1, &mut out);
    if known == WireFormat::AnalyzeClosureRequest {
        out.push_str(
            ",\n  \"closure\": {\n    \"mode\": \"emit\",\n    \"artifact\": {\n      \"file\": \"closure.json\"\n    },\n    \"checker\": \"ordinary\"\n  }",
        );
    }
    out.push_str("\n}");
    Ok(out)
}

/// The one node of the replay example's package, and the obligation that
/// names it.
const NODE_PACKAGE: &str = "{\"lock\":{\"sources\":[{\"authority\":\"example\",\"identity\":\"entry\"}]},\"name\":\"example\",\"semantic_graph\":{\"nodes\":[{\"check_mode\":\"linked\",\"declaration\":{\"qualified_name\":[\"entry\"]},\"node_id\":{\"ordinal\":0,\"package\":\"example\",\"path\":[\"entry\"]},\"node_tag\":\"function\"}]}}";
const REPLAY_TARGET: &str = "{\"arguments\":false,\"members\":{\"function\":\"entry\"},\"occurrence_key\":{\"node_id\":{\"ordinal\":0,\"package\":\"example\",\"path\":[\"entry\"]},\"ordinal\":\"0\",\"role\":\"declaration\"},\"over\":null}";
macro_rules! replay_invocation_json {
    () => {
        "{\"authority\":\"example\",\"identity\":\"replay-example-invocation\",\"revision\":\"1\",\"revision_namespace\":\"example\"}"
    };
}
const REPLAY_INVOCATION: &str = replay_invocation_json!();
const SOURCE_INPUT: &str = concat!(
    "{\"assignments\":[],\"invocation\":",
    replay_invocation_json!(),
    ",\"kind\":\"input\"}"
);
const NODE_OBLIGATION: &str = "{\"model\":null,\"node_id\":{\"ordinal\":0,\"package\":\"example\",\"path\":[\"entry\"]},\"ordinal\":0}";

#[cfg(test)]
mod tests {
    use super::is_missing_member;

    #[test]
    #[ix_trace_rs::trace("FR-620-AC-23", "FR-620-AC-24")]
    fn closure_request_shape_reports_missing_wrapper_members() {
        use super::{admit, Family};

        let request = serde_json::json!({
            "program": {"source": {"file":"p.native","authority":"a","identity":"i","document":"d","formal_revision":1}}
        });
        let cases = [
            (None, "/closure"),
            (
                Some(serde_json::json!({"artifact":{"file":"proof.json"},"checker":"ordinary"})),
                "/closure/mode",
            ),
            (
                Some(serde_json::json!({"mode":"emit","artifact":{},"checker":"ordinary"})),
                "/closure/artifact/file",
            ),
            (
                Some(serde_json::json!({"mode":"emit","artifact":{"file":"proof.json"}})),
                "/closure/checker",
            ),
        ];
        for (closure, expected) in cases {
            let mut document = serde_json::json!({
                "format":"native-analyze-closure/1",
                "request":request
            });
            if let Some(closure) = closure {
                document["closure"] = closure;
            }
            let bytes = serde_json::to_vec(&document).expect("request is valid JSON");
            let error = admit(Family::Analyze, &bytes).expect_err("shape is incomplete");
            assert!(error.to_string().contains(expected), "{error}");
        }
    }

    #[test]
    #[ix_trace_rs::trace("FR-620-AC-23", "FR-620-AC-24")]
    fn legacy_analyze_does_not_admit_the_closure_wrapper_member() {
        use super::{admit, Family};

        let bytes = br#"{
            "format":"native-analyze/1",
            "request":{"program":{"source":{"file":"p.native","authority":"a","identity":"i","document":"d","formal_revision":1}}},
            "closure":{"mode":"emit","artifact":{"file":"proof.json"},"checker":"ordinary"}
        }"#;
        assert!(admit(Family::Analyze, bytes).is_ok());
        let error = serde_json::from_slice::<
            fsl_foundation::serde_object::Object<super::super::wire::Envelope<'_>>,
        >(bytes)
        .expect_err("legacy reader rejects the closure member");
        assert!(error.to_string().contains("closure"));
    }

    #[test]
    #[ix_trace_rs::trace("FR-620-AC-23", "FR-620-AC-24")]
    fn closure_request_example_carries_the_closed_wrapper() {
        let example = super::super::request_example("native-analyze-closure/1", None)
            .expect("closure format is catalogued");
        let value: serde_json::Value = serde_json::from_str(&example).expect("example is JSON");
        assert_eq!(value["format"], "native-analyze-closure/1");
        assert_eq!(value["closure"]["mode"], "emit");
        assert_eq!(value["closure"]["artifact"]["file"], "closure.json");
        assert_eq!(value["closure"]["checker"], "ordinary");
        assert!(value["request"].is_object());
    }

    #[test]
    #[ix_trace_rs::trace("FSpec-FR-833-AC-3", "FSpec-FR-833-AC-4", "FSpec-FR-833-AC-5")]
    fn prove_preflight_requires_one_subject_and_nonempty_claim_items() {
        use super::{admit, Family};
        use fsl_foundation::Code;
        for request in [
            serde_json::json!({"items": [{"claim": "Safe"}]}),
            serde_json::json!({
                "program": {"source": {"file":"p.native","authority":"a","identity":"i","document":"d","formal_revision":1}},
                "package": {"directory":"pkg"},
                "items": [{"claim":"Safe"}]
            }),
            serde_json::json!({
                "program": {"source": {"file":"p.native","authority":"a","identity":"i","document":"d","formal_revision":1}},
                "items": []
            }),
            serde_json::json!({
                "program": {"source": {"file":"p.native","authority":"a","identity":"i","document":"d","formal_revision":1}},
                "items": [{"claim":"Safe","kind":"simulation"}]
            }),
            serde_json::json!({
                "program": {"source": {"file":"p.native","authority":"a","identity":"i","document":"d","formal_revision":1}},
                "items": [{"claim":"Safe","candidates":[]}]
            }),
        ] {
            let bytes = serde_json::to_vec(&serde_json::json!({
                "format":"native-prove/1", "request":request
            }))
            .unwrap();
            let error = admit(Family::Prove, &bytes).expect_err("invalid prove shape is refused");
            assert_eq!(error.code(), Code::InvalidRequest);
        }
    }

    /// Serde words an absent required member as `missing field`; this pins
    /// the wording `is_missing_member` classifies on.
    #[test]
    fn a_missing_member_is_told_apart_from_other_defects() {
        #[derive(Debug, serde::Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Probe {
            #[allow(dead_code)]
            needed: u8,
        }
        let absent = serde_json::from_str::<Probe>("{}").unwrap_err();
        assert!(is_missing_member(&absent));
        let unknown = serde_json::from_str::<Probe>(r#"{"needed":1,"z":1}"#).unwrap_err();
        assert!(!is_missing_member(&unknown));
        let wrong = serde_json::from_str::<Probe>(r#"{"needed":"x"}"#).unwrap_err();
        assert!(!is_missing_member(&wrong));
    }

    /// An export consults no negotiator.
    struct Unconsulted;

    impl fsl_analyze::analyze::document::Negotiate for Unconsulted {
        fn negotiate(
            &mut self,
            _item: &fsl_analyze::analyze::ClaimItem,
            _candidates: &fsl_route::CandidateOutcome,
            _bounds: &filament_exact::Bounds,
            _storage: &filament_exact::StorageBudget,
            _cancel: &filament_exact::Cancel,
        ) -> Result<
            (
                fsl_route::routing::RouteDisposition,
                Option<fsl_analyze::analyze::DispositionDiagnostic>,
            ),
            filament_exact::Stop,
        > {
            panic!("an export negotiates no item")
        }
    }

    /// The public evidence example must bind against the package re-derived
    /// from the source and model it names before reaching FR-1022's pending
    /// capability result.
    #[test]
    #[ix_trace_rs::trace("FR-1047-AC-7")]
    fn evidence_example_binds_to_its_rederived_counter_package() {
        use crate::command::{ExportSelection, RequestOverrides, RunLimits};

        let text =
            super::super::request_example("native-run/1", Some(ExportSelection::Evidence)).unwrap();
        let positions = ["\"models\":", "\"program\":", "\"export_evidence\":"].map(|member| {
            text.find(member)
                .expect("evidence example member is present")
        });
        assert!(
            positions[0] < positions[1] && positions[1] < positions[2],
            "evidence member order: {text}"
        );
        let models_start = positions[0];
        let models_end = positions[1];
        let model = &text[models_start..models_end];
        let model_members = [
            "\"models\": [",
            "\"format\":",
            "\"source\": {",
            "\"file\":",
            "\"authority\":",
            "\"identity\":",
            "\"document\":",
            "\"formal_revision\":",
        ];
        let mut previous = 0;
        for member in model_members {
            let position = model[previous..]
                .find(member)
                .unwrap_or_else(|| panic!("evidence model member {member} missing: {model}"));
            previous += position + member.len();
        }
        let directory = tempfile::tempdir().unwrap();
        std::fs::write(
            directory.path().join("unit.native"),
            include_str!("../../tests/fixtures/cli-contract/counter.native"),
        )
        .unwrap();
        std::fs::write(
            directory.path().join("counter.json"),
            include_bytes!("../../tests/fixtures/cli-contract/counter.semantic-ir.json"),
        )
        .unwrap();
        let path = directory.path().join("request.json");
        std::fs::write(&path, &text).unwrap();

        assert!(
            ["FSL_TOOL_JAVA", "FSL_TOOL_TLA2TOOLS"]
                .iter()
                .all(|name| std::env::var_os(name).is_none()),
            "the evidence oracle assumes a host with neither FSL_TOOL_JAVA nor FSL_TOOL_TLA2TOOLS"
        );
        let result = super::super::run(&mut crate::command::RunRequest {
            export: Some(ExportSelection::Evidence),
            limits: RunLimits::default(),
            overrides: RequestOverrides::default(),
            ..crate::command::RunRequest::new(&path, &mut Unconsulted)
        })
        .unwrap();
        // FR-1022 (QSL-4108): after binding, an absent tool settles the typed
        // `tool-unavailable` evidence result, which names the re-derived package.
        let document = result.value.as_value()["export_evidence"].clone();
        assert_eq!(result.exit_code, 21, "{document}");
        assert_eq!(document["value"], "unsupported", "{document}");
        assert_eq!(document["tool"], "tlc", "{document}");
        assert_eq!(
            document["diagnostics"][0]["code"], "tool-unavailable",
            "{document}"
        );
        let example: serde_json::Value = serde_json::from_str(&text).unwrap();
        assert_eq!(
            document["package"], example["request"]["export_evidence"]["package"],
            "{document}"
        );
    }
}
