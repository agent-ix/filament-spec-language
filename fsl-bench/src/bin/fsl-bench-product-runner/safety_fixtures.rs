// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent public requests and matching TLC inputs for ordinary safety.

use fsl_bench::field_fixture::{fixture_with_property, Family, Variant};
use ix_trace_rs::implements;
use serde_json::json;
use std::fs;
use std::io;
use std::path::Path;

struct Case {
    name: &'static str,
    family: Family,
    size: usize,
    states: u64,
    transitions: u64,
    explicit_noops: u64,
    depth: u64,
    wall_ceiling_ns: Option<u64>,
}

const CASES: [Case; 3] = [
    Case {
        name: "commit-12",
        family: Family::TwoPhaseCommit,
        size: 12,
        states: 539_634,
        transitions: 4_844_412,
        explicit_noops: 539_634,
        depth: 26,
        wall_ceiling_ns: Some(4_700_000_000),
    },
    Case {
        name: "commit-14",
        family: Family::TwoPhaseCommit,
        size: 14,
        states: 4_815_738,
        transitions: 49_702_544,
        explicit_noops: 4_815_738,
        depth: 30,
        wall_ceiling_ns: Some(44_660_000_000),
    },
    Case {
        name: "mutex-7",
        family: Family::Mutex,
        size: 7,
        states: 576,
        transitions: 3_264,
        explicit_noops: 576,
        depth: 8,
        wall_ceiling_ns: None,
    },
];

#[implements("NFR-141-AC-33")]
pub(super) fn write(directory: &Path) -> io::Result<()> {
    fs::create_dir(directory)?;
    for case in CASES {
        let row = directory.join(case.name);
        fs::create_dir(&row)?;
        let exclusion = (0..case.size)
            .flat_map(|left| ((left + 1)..case.size).map(move |right| (left, right)))
            .map(|(left, right)| {
                format!("(self.participant{left} != 2 or self.participant{right} != 2)")
            })
            .collect::<Vec<_>>()
            .join(" and ");
        let (claim, property) = match case.family {
            Family::Mutex => (
                "MutualExclusion",
                Some(("MutualExclusion", exclusion.as_str())),
            ),
            _ => ("TypeSafety", None),
        };
        let model = fixture_with_property(case.family, case.size, Variant::Split, property);
        fs::write(row.join("model.json"), model.document())?;
        fs::write(row.join("program.fsl"), model.unit())?;
        fs::write(row.join("initial.json"), model.snapshot())?;

        let source = |file, document, identity| {
            json!({
                "authority": "bench",
                "document": document,
                "file": file,
                "formal_revision": 1,
                "identity": identity,
            })
        };
        let request = json!({
            "format": "native-analyze/1",
            "request": {
                "documents": [{"file": "initial.json"}],
                "engine_set": "linked",
                "items": [{"claim": claim}],
                "models": [{
                    "format": "semantic-ir/2.0.0",
                    "source": source("model.json", "SafetyDomain", format!("{}-domain", case.name)),
                }],
                "program": {
                    "source": source("program.fsl", "Safety", format!("{}-safety", case.name)),
                },
            },
        });
        fs::write(row.join("analyze.json"), serde_json::to_vec(&request)?)?;

        let module = case.family.module_name();
        fs::write(
            row.join(format!("{module}.tla")),
            case.family.module_source(),
        )?;
        // The public FSL fixture represents stutter with a labeled no-op.
        // TLC traverses Next, whose terminal Commit states have no action.
        fs::write(
            row.join(format!("{module}.cfg")),
            format!(
                "CONSTANT N = {}\nSPECIFICATION Spec\nINVARIANT {claim}\nCHECK_DEADLOCK FALSE\n",
                case.size
            ),
        )?;
        fs::write(
            row.join("expected.json"),
            serde_json::to_vec_pretty(&json!({
                "claim": claim,
                "workers": 1,
                "states": case.states,
                "fsl_transitions": case.transitions,
                "fsl_explicit_noops": case.explicit_noops,
                "fsl_depth": case.depth,
                "tlc_generated_states": case.transitions - case.explicit_noops + 1,
                "fsl_wall_ceiling_ns": case.wall_ceiling_ns,
                "fsl_peak_bytes_per_state_ceiling": case.wall_ceiling_ns.map(|_| 512),
            }))?,
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::Value;

    #[test]
    #[trace("NFR-141-AC-33")]
    fn safety_fixtures_pair_the_public_claim_and_tlc_invariant() {
        let directory = tempfile::tempdir().unwrap();
        let root = directory.path().join("inputs");
        write(&root).unwrap();
        for case in CASES {
            let row = root.join(case.name);
            let request: Value =
                serde_json::from_slice(&fs::read(row.join("analyze.json")).unwrap()).unwrap();
            let expected: Value =
                serde_json::from_slice(&fs::read(row.join("expected.json")).unwrap()).unwrap();
            let claim = if case.family == Family::Mutex {
                "MutualExclusion"
            } else {
                "TypeSafety"
            };
            assert_eq!(request["request"]["items"], json!([{"claim": claim}]));
            assert_eq!(request["request"]["engine_set"], "linked");
            let module = case.family.module_name();
            let config = fs::read_to_string(row.join(format!("{module}.cfg"))).unwrap();
            assert!(config
                .lines()
                .any(|line| line == format!("INVARIANT {claim}")));
            let program = fs::read_to_string(row.join("program.fsl")).unwrap();
            assert!(program.contains(&format!("invariant {claim} ")));
            if case.family == Family::Mutex {
                assert!(program.contains("self.participant0 != 2 or self.participant6 != 2"));
                assert!(program.contains("self.participant5 != 2 or self.participant6 != 2"));
            }
            assert_eq!(expected["states"], case.family.expected_states(case.size));
            assert_eq!(expected["fsl_explicit_noops"], expected["states"]);
        }
    }
}
