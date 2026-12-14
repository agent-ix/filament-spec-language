// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-345 "Where it runs": the real profile-layering corpus, generated at run
//! time. Every unit selects a model by its package identity, so the corpus is
//! derived from the untimed model's bytes. It is not committed: `make
//! refinement-layering` runs the developer CLI, which reads
//! `examples/config-version/model.semantic-ir.json` and passes its bytes to
//! `generate_corpus`; that builds the timed model the temporal entries
//! select and writes every entry into a directory the gate reads. It reads
//! no file itself.
//!
//! The corpus holds, for each of FSpec FR-453's edges E1 to E6, a `case`
//! both layers refuse with a typed refusal, a `case` over the edge's
//! distinguishing form and a `distinguishing` entry; and for each of the six
//! layers one `witness` entry, whose unit selects only that layer and holds
//! one clause.

use std::fs;
use std::path::Path;

use fsl_semantics::value::HeaderLayer;
use ix_trace_rs::implements;
use serde_json::{json, Value};

use super::{Edge, EDGES};

/// The bytes of `examples/config-version/model.semantic-ir.json`, the untimed
/// model every entry but the temporal ones selects, of the FSL revision this
/// crate is built from.
pub const CONFIG_VERSION_MODEL: &[u8] =
    include_bytes!("../../../../examples/config-version/model.semantic-ir.json");

/// Why the layering corpus could not be generated (FR-345-AC-14).
#[derive(Debug, thiserror::Error)]
pub enum CorpusError {
    /// A model is not the JSON document its package identity is read from.
    #[error("refinement: cannot generate the corpus from {model}: {detail}")]
    Model {
        /// The model that failed: its path, or its package identity.
        model: String,
        /// What is wrong with it.
        detail: String,
    },
    /// An edge has no distinguishing form.
    #[error("refinement: the edge {edge} has no distinguishing form")]
    NoDistinguishingForm {
        /// The edge's name.
        edge: String,
    },
    /// A corpus file could not be written.
    #[error("refinement: cannot generate the corpus at {path}: {source}")]
    Write {
        /// The corpus path that failed.
        path: String,
        /// The I/O failure.
        #[source]
        source: std::io::Error,
    },
}

/// The timed model's package identity.
const TIMED_PACKAGE: &str = "example/layering-timer";
const TIMED_VERSION: &str = "1.0.0";
/// The model file's name inside each entry directory.
const MODEL_FILE: &str = "model.semantic-ir.json";
const AUTHORITY: &str = "agent-ix";

/// One model an entry selects: its bytes and the identity a `model`
/// statement repeats, read from the bytes.
struct Model {
    bytes: Vec<u8>,
    identity: String,
}

impl Model {
    fn of(bytes: Vec<u8>, model: &str) -> Result<Self, CorpusError> {
        let invalid = |detail: String| CorpusError::Model {
            model: model.to_owned(),
            detail,
        };
        let document: Value =
            serde_json::from_slice(&bytes).map_err(|error| invalid(error.to_string()))?;
        let member = |name: &str| {
            document["package"][name]
                .as_str()
                .map(str::to_owned)
                .ok_or_else(|| invalid(format!("no package.{name}")))
        };
        let identity = member("identity")?;
        Ok(Self { bytes, identity })
    }

    /// The unit under `layer` selecting this model as `M`, holding `body`.
    fn unit(&self, layer: HeaderLayer, body: &str) -> String {
        format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"{}\";\n\
             model M = {:?};\n{body}",
            layer.identity(),
            self.identity
        )
    }
}

/// The time units and the dense time source of `M`, in ms (ADR-026).
const TIME: &str = "dimension Time;\nunit s : Time = rational(1, 1);\n\
     unit ms : Time = rational(1, 1000) * s;\ntime M dense unit ms;\n";

/// A unit both sides of every edge refuse with a typed refusal: the bounded
/// `versionNumber` (`[0, 1000]`) compared with a Boolean.
const REFUSED: &str =
    "invariant Refused using v on M::ConfigVersion at current { self.versionNumber = true }\n";

/// Which model a unit selects.
#[derive(Clone, Copy)]
enum Selects {
    /// The config-version model.
    Untimed,
    /// The generated timed model.
    Timed,
}

/// The form each edge's child adds over its parent (FSpec FR-453 "Each
/// layer is a subset users pick"), and the model it is written over;
/// `None` for a pair that is no FR-453 edge.
fn distinguishing(edge: &Edge) -> Option<(Selects, String)> {
    use HeaderLayer::{
        ModelComplete, StateCore, StateGraph, StateQueries, TemporalComplete, ValueComplete,
    };
    let untimed = |body: &str| Some((Selects::Untimed, body.to_owned()));
    match (edge.parent, edge.child) {
        // A named predicate.
        (StateCore, StateQueries) => untimed(PREDICATE),
        // Object navigation.
        (StateQueries, StateGraph) | (ValueComplete, ModelComplete) => untimed(NAVIGATION),
        // A function, a complete-value declaration.
        (StateCore, ValueComplete) | (StateGraph, ModelComplete) => untimed(FUNCTION),
        // A `time` member of a state model (FSpec FR-453-AC-7).
        (ModelComplete, TemporalComplete) => {
            Some((Selects::Timed, format!("{TIME}{TIMED_INVARIANT}")))
        }
        _ => None,
    }
}

const PREDICATE: &str = "predicate AtMost using v(n: Integer): Boolean { n <= 1000 }\n\
     invariant Bounded using v on M::ConfigVersion at current { AtMost(self.versionNumber) }\n";
const NAVIGATION: &str =
    "invariant NoCycle using v on M::ConfigVersion at current { not reaches(self, self, parent) }\n";
const FUNCTION: &str = "function atMost using v(n: Integer): Boolean pure { n <= 1000 }\n\
     invariant Bounded using v on M::ConfigVersion at current { atMost(self.versionNumber) }\n";
const TIMED_INVARIANT: &str =
    "invariant Armed using v on M::Timer at current { self.armed or not self.armed }\n";

/// The witness unit for `layer`: the forms its row admits, holding one
/// `invariant` clause, the witness item, and the model it is written over.
fn witness_unit(layer: HeaderLayer) -> (Selects, String) {
    let untimed = |body: &str| (Selects::Untimed, body.to_owned());
    match layer {
        // A bounded-scalar invariant.
        HeaderLayer::StateCore => untimed(
            "invariant Bounded using v on M::ConfigVersion at current { self.versionNumber <= 1000 }\n",
        ),
        // A named-predicate query.
        HeaderLayer::StateQueries => untimed(PREDICATE),
        // A reachability invariant over a finite universe.
        HeaderLayer::StateGraph => untimed(NAVIGATION),
        // A validation function over values.
        HeaderLayer::ValueComplete => untimed(FUNCTION),
        // Navigation and a function together.
        HeaderLayer::ModelComplete => untimed(
            "function atMost using v(n: Integer): Boolean pure { n <= 1000 }\n\
             invariant Ordered using v on M::ConfigVersion at current { \
             not reaches(self, self, parent) and atMost(self.versionNumber) }\n",
        ),
        // FSpec FR-453-AC-8: a `time` member, the clock field `x`, a reset,
        // a guard `x >= 1 ms`, a time invariant and one `invariant` clause.
        HeaderLayer::TemporalComplete => (
            Selects::Timed,
            format!(
                "{TIME}post Arm using v on M::Timer::arm {{ self.armed and self.x = 0 ms }}\n\
                 pre Fire using v on M::Timer::fire {{ self.armed and self.x >= 1 ms }}\n\
                 time invariant Deadline when {{ self.armed }} {{ self.x <= 5 ms }}\n\
                 {TIMED_INVARIANT}"
            ),
        ),
    }
}

/// The timed model: the object `Timer` with the Boolean `armed` and the
/// clock `x`, the operations `arm` (modifies both) and `fire` (modifies
/// `armed`), and one closed population.
fn timed_document() -> Vec<u8> {
    let ident = |suffix: &str| format!("ix://{TIMED_PACKAGE}/{suffix}");
    let origin = |identity: &str| {
        json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
            "inputIdentities": [identity]}})
    };
    let field = |name: &str, type_ref: &str| {
        let identity = ident(&format!("Timer/{name}"));
        json!({
            "identity": identity, "name": name, "typeRef": type_ref, "presence": "required",
            "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false,
                "unique": type_ref != "ix://filament/native/Clock"},
            "origin": origin(&identity),
        })
    };
    let operation = |name: &str, modifies: &[&str]| {
        let identity = ident(&format!("Timer/{name}"));
        json!({
            "identity": identity, "name": name, "params": [], "pre": [], "post": [],
            "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
                "startLine": 1, "startColumn": 1}},
            "frame": {
                "modifies": modifies.iter().map(|field| ident(&format!("Timer/{field}"))).collect::<Vec<_>>(),
                "modifies_receiver": [], "creates": [], "deletes": [],
            },
        })
    };
    let construct = |name: &str, meaning: &str| {
        json!({"kind": {"module": TIMED_PACKAGE, "name": name}, "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record", "members": {},
                "meaning": meaning}})
    };
    let timer = ident("Timer");
    let population = ident("timers");
    json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": ident("spec"), "version": TIMED_VERSION, "dialect": "spec-bundle"},
        "package": {"identity": TIMED_PACKAGE, "version": TIMED_VERSION,
            "mappingVersions": [], "profileVersions": []},
        "occurrences": [], "extensions": [],
        "constructs": [
            construct("object_type", fsl_semantics::model::intake::meaning::OBJECT_TYPE),
            construct("population", fsl_semantics::model::intake::meaning::POPULATION),
        ],
        "types": [{
            "identity": timer, "displayName": timer,
            "kind": {"module": TIMED_PACKAGE, "name": "object_type"}, "roles": [],
            "origin": origin(&timer), "constraints": [], "extensions": [],
            "unknownPolicy": "reject", "supertypes": [], "relationships": [],
            "fields": [field("armed", "ix://filament/native/Boolean"),
                field("x", "ix://filament/native/Clock")],
            "operations": [operation("arm", &["armed", "x"]), operation("fire", &["armed"])],
        }],
        "populations": [{
            "identity": population, "displayName": population,
            "kind": {"module": TIMED_PACKAGE, "name": "population"},
            "members": [timer], "extent": "closed", "origin": origin(&population),
        }],
    })
    .to_string()
    .into_bytes()
}

/// One entry's files: its `entry.json` and the unit and model files it
/// names.
struct Entry {
    directory: String,
    entry: Value,
    files: Vec<(&'static str, Vec<u8>)>,
}

fn source(path: &str, name: &str) -> Value {
    json!({
        "path": path,
        "authority": AUTHORITY,
        "identity": format!("ix://example/refinement-layering/{name}"),
    })
}

/// A `case` or `distinguishing` entry over `edge`: one unit under the
/// edge's parent and the same unit under its child.
fn pair(kind: &str, name: &str, edge: &Edge, model: &Model, body: &str) -> Entry {
    Entry {
        directory: name.to_owned(),
        entry: json!({
            "kind": kind,
            "parent": source("parent.native", &format!("{name}/parent")),
            "child": source("child.native", &format!("{name}/child")),
            "packages": [MODEL_FILE],
            "dependencies": [],
        }),
        files: vec![
            ("parent.native", model.unit(edge.parent, body).into_bytes()),
            ("child.native", model.unit(edge.child, body).into_bytes()),
            (MODEL_FILE, model.bytes.clone()),
        ],
    }
}

fn witness(layer: HeaderLayer, model: &Model, body: &str) -> Entry {
    let name = format!("witness-{}", layer_slug(layer));
    Entry {
        entry: json!({
            "kind": "witness",
            "unit": source("unit.native", &name),
            "layer": layer.identity(),
            "packages": [MODEL_FILE],
            "dependencies": [],
        }),
        files: vec![
            ("unit.native", model.unit(layer, body).into_bytes()),
            (MODEL_FILE, model.bytes.clone()),
        ],
        directory: name,
    }
}

/// The layer identity's name between `filament.` and `/v1`, for a directory.
// Intake proof: the_generated_corpus_compares_every_edge (tests/refinement_layering.rs).
// The slug is spelled from the layer's identity text, never branched on.
#[ix_trace_rs::string_edge]
fn layer_slug(layer: HeaderLayer) -> String {
    layer
        .identity()
        .trim_start_matches("filament.")
        .trim_end_matches("/v1")
        .replace('.', "-")
}

/// Every entry of the real corpus, over the untimed model `untimed` and the
/// timed model `timed`.
fn entries(untimed: &Model, timed: &Model) -> Result<Vec<Entry>, CorpusError> {
    let model = |selects| match selects {
        Selects::Untimed => untimed,
        Selects::Timed => timed,
    };
    let mut entries = Vec::new();
    for edge in &EDGES {
        let name = edge.name.to_ascii_lowercase();
        entries.push(pair(
            "case",
            &format!("{name}-refused"),
            edge,
            untimed,
            REFUSED,
        ));
        let (selects, body) =
            distinguishing(edge).ok_or_else(|| CorpusError::NoDistinguishingForm {
                edge: edge.name.to_owned(),
            })?;
        let over = model(selects);
        entries.push(pair("case", &format!("{name}-form"), edge, over, &body));
        entries.push(pair(
            "distinguishing",
            &format!("{name}-distinguishing"),
            edge,
            over,
            &body,
        ));
    }
    for layer in HeaderLayer::ALL {
        let (selects, body) = witness_unit(layer);
        entries.push(witness(layer, model(selects), &body));
    }
    Ok(entries)
}

/// Write the real layering corpus into `out`, from the bytes of the untimed
/// model. It reads no file and commits nothing.
///
/// # Errors
/// [`CorpusError::Model`] when the model is not a JSON document with a
/// package identity, and [`CorpusError::Write`] when a corpus file cannot be
/// written.
#[implements("FR-345-AC-14")]
pub fn generate_corpus(untimed_model: &[u8], out: &Path) -> Result<(), CorpusError> {
    let untimed = Model::of(untimed_model.to_vec(), "the untimed model")?;
    let timed = Model::of(timed_document(), TIMED_PACKAGE)?;
    for entry in entries(&untimed, &timed)? {
        let directory = out.join(&entry.directory);
        let write_error = |path: &Path, source| CorpusError::Write {
            path: path.display().to_string(),
            source,
        };
        fs::create_dir_all(&directory).map_err(|source| write_error(&directory, source))?;
        let entry_path = directory.join("entry.json");
        fs::write(&entry_path, entry.entry.to_string())
            .map_err(|source| write_error(&entry_path, source))?;
        for (name, bytes) in entry.files {
            let path = directory.join(name);
            fs::write(&path, bytes).map_err(|source| write_error(&path, source))?;
        }
    }
    Ok(())
}
