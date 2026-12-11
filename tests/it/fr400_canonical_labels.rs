// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-8 over the canonical atom labels of the source route (FR-931),
//! which read a checked node's aggregate type argument alias beside its type:
//! a local alias, a chain of aliases, a model alias and a model scalar.

use std::fmt::Write as _;

use ix_trace_rs::trace;
use serde_json::json;

use super::request_surface_s1_16::{declaring_low, model_with_xs, run_with, MS_UNITS};

const EXPECTED: &str = include_str!("fr400_canonical_labels.expected");

/// FR-400-AC-8: the labels of every atom do not change when the checked body
/// moves.
#[test]
#[trace("FR-400-AC-8", "FR-400-AC-77", "FR-931-AC-16")]
fn the_source_route_prints_the_recorded_atom_labels() {
    let local = |argument: &str| {
        format!(
            "holds(let q: Sequence<Integer>[0, 2] = \
             sequence[c.versionNumber, c.versionNumber] \
             in count<{argument}>(x in q: x > 1) >= 1)"
        )
    };
    let model = model_with_xs();
    let cases = [
        ("type Small = Int[0, 2];", local("Small"), None),
        (
            "type Small = Tiny;\ntype Tiny = Int[0, 2];",
            local("Small"),
            None,
        ),
        (
            "type Small = Int[0, 4];",
            "holds(count<Small>(x in c.xs: x>1) >= 1)".to_owned(),
            Some(model.as_slice()),
        ),
        (
            "",
            "holds(sum<Config::Total>(x in c.xs: x) <= 9)".to_owned(),
            Some(model.as_slice()),
        ),
        (
            "",
            "holds(sum<Config::D>(x in c.ds: x) >= 0 ms \
             and count<Config::Quad>(x in c.xs: x>1) >= 1)"
                .to_owned(),
            Some(model.as_slice()),
        ),
    ];
    let mut labels = String::new();
    for (declarations, leaf, model) in cases {
        let declarations = if model.is_some() {
            format!("{MS_UNITS}{declarations}")
        } else {
            declarations.to_owned()
        };
        let unit = declaring_low(&declarations, &leaf);
        let (code, value) = run_with(
            &unit,
            true,
            ("tl_lowering", json!({"clause": "Low"})),
            model,
        );
        assert_eq!(code, 0, "{value}\n{unit}");
        let atoms = &value["tl_lowering"]["atoms"];
        writeln!(labels, "{atoms}").expect("writing to a string succeeds");
    }
    if let Some(path) = std::env::var_os("FR400_PARITY_CAPTURE_PATH") {
        let path = std::path::PathBuf::from(path);
        std::fs::create_dir_all(&path).expect("create the capture directory");
        std::fs::write(path.join("fr400_canonical_labels.expected"), &labels)
            .expect("capture the labels");
        return;
    }
    assert_eq!(labels, EXPECTED);
}
