// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared timed skew fixture and the exact claim text used by its consumers.

use serde_json::{json, Value};

use crate::timed_world::{self, World, DENSE};

pub(crate) const PROFILES: &str = "profile ev = \"filament.temporal.timed/v1\";\n\
     profile inf = \"filament.temporal.infinite-trace/v1\";\n";

/// `probabilistic name` over every scheduler.
pub(crate) fn every(name: &str, form: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) under every scheduler on origin \
         {{ {form} }}\n"
    )
}

pub(super) fn model(document: &[u8], body: &str) -> World {
    timed_world::world(document, PROFILES, &format!("{DENSE}{body}"))
}

/// `document` with the Boolean parameter `lost` on its first operation.
pub(super) fn with_lost(document: &[u8], operation: &str) -> Vec<u8> {
    let mut package: Value = serde_json::from_slice(document).expect("JSON");
    package["types"][1]["operations"][0]["params"] = json!([{
        "identity": timed_world::ident(&format!("Call/{operation}/lost")),
        "name": "lost",
        "typeRef": "ix://filament/native/Boolean",
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"source": {"sourceIdentity": timed_world::ident("spec"),
            "path": "spec.fspec", "startLine": 1, "startColumn": 1}},
    }]);
    serde_json::to_vec(&package).expect("serializes")
}

/// QSL-3445: `first` runs at a time `t` in [0, 1] ms, resets `x` and draws
/// `lost`. When lost, `inflight` holds from `t` and `late` from 2 ms; when
/// not, `inflight` holds from 1 ms and `late` from `t + 2` ms.
pub(crate) fn skew(claims: &str) -> World {
    let document = with_lost(
        &timed_world::document(
            &["x", "y"],
            &[
                ("first", &["phase", "inflight", "x"]),
                ("start", &["phase", "inflight"]),
                ("left", &["phase", "late"]),
                ("right", &["phase", "late"]),
            ],
        ),
        "first",
    );
    model(
        &document,
        &format!(
            "pre First using v on M::Call::first {{ self.phase = 0 }}\n\
             post FirstDone using v on M::Call::first {{ self.phase = 1 and self.inflight = lost and self.x = 0 ms }}\n\
             random M::Call::first(lost) ~ {{ true: 1, false: 1 }};\n\
             pre Start using v on M::Call::start {{ self.phase = 1 and not self.inflight and self.y >= 1 ms }}\n\
             post Started using v on M::Call::start {{ self.phase = 2 and self.inflight = true }}\n\
             pre Left using v on M::Call::left {{ self.phase = 1 and self.inflight and self.y >= 2 ms }}\n\
             post LeftDone using v on M::Call::left {{ self.phase = 3 and self.late = true }}\n\
             pre Right using v on M::Call::right {{ self.phase = 2 and self.x >= 2 ms }}\n\
             post RightDone using v on M::Call::right {{ self.phase = 3 and self.late = true }}\n\
             time invariant Initial when {{ self.phase = 0 }} {{ self.y <= 1 ms }}\n\
             time invariant Lost when {{ self.phase = 1 and self.inflight }} {{ self.y <= 2 ms }}\n\
             time invariant Kept when {{ self.phase = 1 and not self.inflight }} {{ self.y <= 1 ms }}\n\
             time invariant Started when {{ self.phase = 2 }} {{ self.x <= 2 ms }}\n\
             {claims}"
        ),
    )
}
