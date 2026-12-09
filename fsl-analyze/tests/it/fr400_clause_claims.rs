// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-8 over the occurrence a certificate request names a clause item
//! by: `clause_claim` finds the clause's node by clause equality, so the keys
//! are recorded for clauses that differ only in name beside ones that differ
//! in formula and activation.

use std::fmt::Write as _;

use fsl_analyze::model_check::ModelCheckRequest;
use ix_trace_rs::trace;
use serde_json::json;

use crate::counter::UNLIMITED;
use crate::model_world::{self, Clause, World, BOUNDED};

const EXPECTED: &str = include_str!("fr400_clause_claims.expected");

/// FR-400-AC-8: the certificate occurrence key of every clause does not change
/// when the clause type moves.
#[test]
#[trace("FR-400-AC-8")]
fn each_clause_is_claimed_by_the_recorded_occurrence() {
    let clause = |formula| Clause {
        activation: "on origin",
        formula,
    };
    let world = World::new(
        model_world::counter(),
        "post Toggle using v on M::Counter::inc { self.value = 3 - pre(self.value) }\n",
        BOUNDED,
        &[
            clause("always[0,2] holds(c.value = 0)"),
            clause("always[0,2] holds(c.value = 0)"),
            clause("eventually[0,2] holds(c.value = 1)"),
        ],
        &[("a", json!({"value": {"integer": "0"}}))],
    );
    let subject = world.subject(&["a"], UNLIMITED);
    let claims = world
        .extra
        .clauses
        .iter()
        .fold(String::new(), |mut text, clause| {
            let claim = ModelCheckRequest::clause_claim(&subject, clause);
            writeln!(text, "{}|{claim:?}", clause.name()).expect("writing to a string succeeds");
            text
        });
    if let Some(path) = std::env::var_os("FR400_PARITY_CAPTURE_PATH") {
        let path = std::path::PathBuf::from(path);
        std::fs::create_dir_all(&path).expect("create the capture directory");
        std::fs::write(path.join("fr400_clause_claims.expected"), &claims)
            .expect("capture the claims");
        return;
    }
    assert_eq!(claims, EXPECTED);
}
