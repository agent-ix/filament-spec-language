// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-350: independently specified specialized values retain their native shape.

use std::ffi::OsString;
use std::fs;

use serde_json::{json, Value};

/// Independently specified RUN019 inputs and complete native expected value.
pub struct SpecializedFixture {
    corpus: tempfile::TempDir,
    fspec: tempfile::TempDir,
    document: Value,
    request_file: String,
    expected_exit: u8,
}

impl Default for SpecializedFixture {
    fn default() -> Self {
        Self::new()
    }
}

impl SpecializedFixture {
    /// Stage the complete independently authored Pick input and oracle.
    pub fn new() -> Self {
        Self::packet("019", false)
    }

    /// Stage an immutable independently authored RUN014, RUN017 or RUN019 packet.
    /// The owning FSL test data is shared with Driver and parity; no FSpec pin
    /// or ambient dependency checkout supplies these request/oracle bytes.
    pub fn packet(number: &str, refusal: bool) -> Self {
        assert!(matches!(number, "014" | "017" | "019"));
        let corpus = tempfile::tempdir().unwrap();
        let fspec = crate::published_fspec::directory("proposals/");
        let mode = if refusal { "refusal" } else { "positive" };
        let request_file = format!("run-{number}-{mode}-run.json");
        let mut names = vec![
            ("source", format!("run-{number}.native")),
            ("input", request_file.clone()),
        ];
        if number != "019" {
            names.extend([
                ("model", format!("run-{number}-model.json")),
                ("input", format!("run-{number}-start.json")),
            ]);
        }
        let mut files = Vec::new();
        for (kind, name) in names {
            let bytes = fsl_conformance::specialized_test_assets::file(&name)
                .expect("the immutable independent packet contains every declared provision");
            fs::write(corpus.path().join(&name), bytes).unwrap();
            files.push(json!({"kind":kind,"path":name}));
        }
        let expected_name = if number == "019" {
            "run-019-expected.json".to_owned()
        } else {
            format!("run-{number}-{mode}-expected.json")
        };
        let packet: Value = serde_json::from_slice(
            fsl_conformance::specialized_test_assets::file(&expected_name)
                .expect("the tracked packet contains its full independent oracle"),
        )
        .unwrap();
        let expected = if number == "019" {
            &packet[mode]
        } else {
            &packet
        };
        let expected_exit = u8::try_from(expected["expected_exit_code"].as_u64().unwrap()).unwrap();
        let document = json!({
            "contract_version":"filament.conformance-corpus/v1",
            "vectors":[{"id":"V1-TOOL-004-specialized", "capability_id":"V1-TOOL-004",
                "class":if refusal { "refusal" } else { "positive" },
                "subject":{"consumer_type":"runtime","operation":"run"},
                "applicability":{"consumer_types":["runtime"]},
                "input":{"files":files},
                "expected":{"disposition":"value","value":expected["value"]}}],
            "results":[], "coverage":{"primary":[{"capability_id":"V1-TOOL-004",
                "applicability":{"consumer_types":["runtime"],
                    "semantic_profiles":["filament.value.complete/v1"]}}],
                "criteria_rollups":[],"consumer_rollups":[]}
        });
        Self {
            corpus,
            fspec,
            document,
            request_file,
            expected_exit,
        }
    }

    /// The actual listed request path for a direct call to the selected host.
    pub fn request_path(&self) -> std::path::PathBuf {
        self.corpus.path().join(&self.request_file)
    }

    /// The independent expected public exit code of the actual host operation.
    pub fn expected_exit(&self) -> u8 {
        self.expected_exit
    }

    /// Change an existing input member independently of the expected document.
    pub fn change_request(&self, pointer: &str, value: Value) {
        let path = self.request_path();
        let mut request: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        *request
            .pointer_mut(pointer)
            .expect("the requested member exists") = value;
        fs::write(path, serde_json::to_vec(&request).unwrap()).unwrap();
    }

    /// Replace an independently specified complete oracle and public exit.
    pub fn replace_expected(&mut self, value: Value, exit: u8) {
        self.document["vectors"][0]["expected"]["value"] = value;
        self.expected_exit = exit;
    }

    /// Remove a provision from the declared closure while preserving its bytes
    /// on disk, so an accidental ambient-file read would still succeed.
    pub fn unlist_file(&mut self, path: &str) {
        let files = self.document["vectors"][0]["input"]["files"]
            .as_array_mut()
            .unwrap();
        let old_count = files.len();
        files.retain(|file| file["path"] != path);
        assert_eq!(files.len() + 1, old_count);
    }

    /// Supply malformed or duplicate request bytes to the shared intake boundary.
    pub fn replace_request_bytes(&self, bytes: &[u8]) {
        fs::write(self.request_path(), bytes).unwrap();
    }

    /// Read the staged raw request for an independently authored input control.
    pub fn request(&self) -> Value {
        serde_json::from_slice(&fs::read(self.request_path()).unwrap()).unwrap()
    }

    /// Append authored declarations to the temporary program while preserving
    /// its original selected source identity and immutable tracked datum.
    pub fn append_program(&self, declarations: &str) {
        use std::io::Write;
        let request = self.request();
        let file = request["request"]["program"]["source"]["file"]
            .as_str()
            .unwrap();
        let mut program = fs::OpenOptions::new()
            .append(true)
            .open(self.corpus.path().join(file))
            .unwrap();
        program.write_all(declarations.as_bytes()).unwrap();
    }

    /// Mutate an existing nested oracle member without altering its outer status.
    pub fn change_expected(&mut self, pointer: &str, value: Value) {
        *self.document["vectors"][0]["expected"]["value"]
            .pointer_mut(pointer)
            .expect("the independent oracle contains the targeted nested member") = value;
    }

    /// Execute through the public qualification assembly and selected host.
    pub fn execute(
        &self,
        host: Option<&dyn crate::qualify::NativeAnalysis>,
    ) -> crate::error::Result<crate::qualification::Execution> {
        fs::write(
            self.corpus.path().join("complete-v1.json"),
            serde_json_canonicalizer::to_vec(&self.document).unwrap(),
        )
        .unwrap();
        crate::qualify::execute_with_analysis(
            &crate::qualify::QualifyInputs {
                fspec: self.fspec.path().to_path_buf(),
                operands: vec![
                    OsString::from("--corpus"),
                    self.corpus.path().as_os_str().to_owned(),
                ],
                matrix: None,
                parity: None,
                parity_count: Some(8),
                inventory: None,
                policy_bindings: None,
            },
            host,
        )
    }
    /// The full expected specialized document, independently derived from Digit.
    pub fn expected(&self) -> Value {
        self.document["vectors"][0]["expected"]["value"].clone()
    }

    /// Change only the independently authored nested candidate oracle.
    pub fn change_expected_candidate(&mut self, candidate: &str) {
        self.document["vectors"][0]["expected"]["value"]["synthesis"]["candidate"]["value"] =
            json!(candidate);
    }
}
