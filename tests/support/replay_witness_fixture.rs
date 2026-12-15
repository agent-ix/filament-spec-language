// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
//! Original private witness source and snapshots shared by owner tests.
use crate::clause_request_fixture::{
    config_version_current_selection, config_version_request_for, document_identity_json,
};
use crate::config_version_fixture::{
    config_version_domain_document, config_version_population_identity,
    CONFIG_VERSION_PACKAGE_IDENTITY,
};
use crate::frame_fixture::object;
use crate::temporal_fixture::document_ref_and_bytes;
use fsl_replay_clause::spine::clause::{run_clause, ClauseRunReport};
use fsl_replay_spine::spine::{default_accounting, ClauseRunRequest, ClauseRunSelection};
use fsl_semantics::model::observation::{ClauseSelection, DocumentRef};
use serde_json::json;
use std::collections::BTreeMap;
/// The `witness` unit's invariants, on `Config::ConfigVersion` at
/// `current`. `L` is `ints(sequence[0, self.versionNumber, self.versionNumber])`:
/// over `self` `mid` (600) it is `[0, 600, 600]`, whose first element at or
/// above 500 is at index 1, with an equal element after it; over `self`
/// `child` (1) it is `[0, 1, 1]`.
pub(crate) const CLAUSES: &[(&str, &str)] = &[
    (
        "AllBelow",
        "forall(n in ints(sequence[0, self.versionNumber, self.versionNumber]): n < 500)",
    ),
    (
        "SomeAtLeast",
        "exists(n in ints(sequence[0, self.versionNumber, self.versionNumber]): n >= 500)",
    ),
    (
        "NotAllBelow",
        "not forall(n in ints(sequence[0, self.versionNumber, self.versionNumber]): n < 500)",
    ),
    (
        "GuardedAll",
        "present(self.parent) implies \
         forall(c in refs(sequence[value(self.parent), self]): c.versionNumber < 500)",
    ),
    (
        "EqualsAll",
        "forall(n in ints(sequence[0, self.versionNumber, self.versionNumber]): n < 500) \
         = present(self.parent)",
    ),
    (
        "LetAll",
        "let k = 500 in \
         forall(n in ints(sequence[0, self.versionNumber, self.versionNumber]): n < k)",
    ),
    (
        "OrAll",
        "forall(n in ints(sequence[0, self.versionNumber, self.versionNumber]): n < 500) \
         or self.versionNumber = 0",
    ),
    (
        "NestedAll",
        "forall(c in ints(sequence[0, self.versionNumber]): \
         forall(d in ints(sequence[0, self.versionNumber]): d <= c + 100))",
    ),
    (
        "FilteredAll",
        "forall(n in filter(m in ints(sequence[0, 1, self.versionNumber]): m > 0): n < 500)",
    ),
    (
        "MappedAll",
        "forall(n in map(m in ints(sequence[0, self.versionNumber]): m + 1): n < 500)",
    ),
    ("FloatOrder", "fl(ONE) < fl(TWO)"),
    ("FloatNot", "not (fl(ONE) < fl(TWO))"),
    ("FloatLet", "let k = 500 in fl(ONE) < fl(TWO)"),
    (
        "FloatOrOperand",
        "self.versionNumber = 0 or fl(ONE) < fl(TWO)",
    ),
    (
        "FloatAndOperand",
        "self.versionNumber > 0 and fl(ONE) < fl(TWO)",
    ),
    (
        "FloatImpliesOperand",
        "self.versionNumber > 0 implies fl(ONE) < fl(TWO)",
    ),
    (
        "NoneSelected",
        "forall(n in filter(m in ints(sequence[0, self.versionNumber]): m > 900): n < 0)",
    ),
    (
        "MatchesParent",
        "present(self.parent) implies self.versionNumber = value(self.parent).versionNumber",
    ),
    (
        "AtLeastParent",
        "present(self.parent) implies self.versionNumber >= value(self.parent).versionNumber",
    ),
];

/// The `witness` unit's text, selecting the `Config` domain package.
pub(crate) fn witness_unit_text() -> String {
    let mut unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {CONFIG_VERSION_PACKAGE_IDENTITY:?};\n"
    );
    // A collection literal takes its type from the parameter it is passed
    // to; each function returns its argument unchanged.
    unit.push_str(
        "function ints using v(xs: Sequence<Integer>[0, 3]): Sequence<Integer>[0, 3] pure { xs }\n\
         function refs using v(xs: Sequence<Config::ConfigVersion>[0, 2]): \
         Sequence<Config::ConfigVersion>[0, 2] pure { xs }\n\
         type Zero = Int[0, 0];\n\
         function fl using v(x: Float64[nearest-even]): Float64[nearest-even] pure { x }\n",
    );
    for (name, body) in CLAUSES {
        let body = body
            .replace("ONE", "float64(bits: 0x3ff0000000000000)")
            .replace("TWO", "float64(bits: 0x4000000000000000)");
        unit.push_str(&format!(
            "invariant {name} using v on Config::ConfigVersion at current {{ {body} }}\n"
        ));
    }
    unit
}
/// A snapshot of the `witness` fixture: `low` holds `root` (0) and `child`
/// (1, parent `root`); `high` holds `root` (0), `mid` (600, parent `root`)
/// and `leaf` (700, parent `mid`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum Snapshot {
    Low,
    High,
}

impl Snapshot {
    pub(crate) fn identity(self) -> &'static str {
        match self {
            Self::Low => "low",
            Self::High => "high",
        }
    }

    pub(crate) fn objects(self) -> Vec<serde_json::Value> {
        match self {
            Self::Low => vec![object("root", 0, None), object("child", 1, Some("root"))],
            Self::High => vec![
                object("root", 0, None),
                object("mid", 600, Some("root")),
                object("leaf", 700, Some("mid")),
            ],
        }
    }

    /// The snapshot's label and bytes.
    pub(crate) fn document(self) -> (DocumentRef, Vec<u8>) {
        document_ref_and_bytes(self.identity(), |label| {
            json!({
                "format": "filament.state.snapshot/v1",
                "identity": document_identity_json(label),
                "observation": "current",
                "anchor": {"kind": "handler", "name": "validate"},
                "model": {
                    "identity": CONFIG_VERSION_PACKAGE_IDENTITY,
                },
                "populations": [{
                    "population": config_version_population_identity(),
                    "complete": true,
                    "objects": self.objects(),
                }],
            })
            .to_string()
            .into_bytes()
        })
    }
}

/// `clause` over `snapshot`, self `self_key`: the selection and the
/// snapshot's bytes by label.
pub(crate) fn selection(
    clause: &str,
    snapshot: Snapshot,
    self_key: &str,
) -> (
    ClauseSelection,
    fsl_semantics::model::observation::DocumentProvision,
) {
    let (label, bytes) = snapshot.document();
    let snapshots = BTreeMap::from([(label.clone(), bytes)]);
    (
        config_version_current_selection(clause, label, self_key),
        snapshots,
    )
}

/// The `witness` unit's `ClauseRunRequest` for `clause` over `snapshot`,
/// self `self_key`, under `work_units`.
pub(crate) fn clause_request(
    clause: &str,
    snapshot: Snapshot,
    self_key: &str,
    work_units: u64,
) -> ClauseRunRequest {
    let (selection, snapshots) = selection(clause, snapshot, self_key);
    let document = config_version_domain_document();
    let packages = fsl_model_intake::package_input([document.as_slice()]).unwrap();
    let mut request = config_version_request_for(
        witness_unit_text(),
        packages,
        "witness.native",
        ClauseRunSelection::Clause(selection),
    );
    request.snapshots = snapshots;
    request.accounting = default_accounting(work_units);
    request
}

/// `clause` run over `snapshot`, self `self_key`, through `run_clause`.
pub(crate) fn run(clause: &str, snapshot: Snapshot, self_key: &str) -> ClauseRunReport {
    run_clause(clause_request(clause, snapshot, self_key, 1_000_000))
        .expect("a well-formed request always reports")
}
pub(crate) fn decisive_witness_wire() -> serde_json::Value {
    let report = run("AllBelow", Snapshot::High, "mid");
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    value["witness"].clone()
}
