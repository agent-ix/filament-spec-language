// SPDX-License-Identifier: AGPL-3.0-or-later
//! Formatter metamorphic oracle over admitted complete-V1 units (FR-003).

use fsl_cst::{CstElement, ParsedSource, TokenClass};
use ix_trace_rs::trace;

use crate::parse::PRELUDE;
use crate::parse_bytes::{keyword_splices, parse_checked, MAX_INPUT_BYTES};

#[cfg(test)]
#[path = "../../fsl-cst/tests/support/complete_grammar_corpus.rs"]
mod seed_corpus;

/// Format every admitted raw or keyword-spliced input and a valid whitespace
/// variant. Check idempotence and the complete significant token/tree shape.
///
/// # Panics
/// Panics when parsing, formatting or its output violates an oracle.
#[trace("FR-003-AC-14")]
pub fn fuzz_fr_003_ac_14(data: &[u8]) {
    let data = &data[..data.len().min(MAX_INPUT_BYTES)];
    for source in [
        String::from_utf8_lossy(data).into_owned(),
        keyword_splices(data),
        whitespace_variant(data),
    ] {
        if let Some(parsed) = parse_checked(&source) {
            check_parsed(&parsed);
        }
    }
}

fn whitespace_variant(data: &[u8]) -> String {
    let seed = format!("{PRELUDE}function fuzz using Complete(x: Integer): Integer pure {{ if true then x + 1 else 0 }}");
    let whitespace = [" ", "\n", "\t", "\r\n", "  "];
    let mut result = String::new();
    for (index, token) in seed.split_whitespace().enumerate() {
        result.push_str(token);
        let choice = data.get(index % data.len().max(1)).copied().unwrap_or(0);
        result.push_str(whitespace[usize::from(choice) % whitespace.len()]);
    }
    result
}

fn check_parsed(parsed: &ParsedSource) {
    let formatted = fsl_cst::format::format(parsed).expect("admitted complete-V1 unit formats");
    let reparsed = parse_checked(&formatted).expect("formatted source is admitted");
    let tokens = |source: &ParsedSource| {
        source
            .cst()
            .tokens()
            .iter()
            .filter(|token| token.class() == TokenClass::Token)
            .map(|token| token.spelling().to_vec())
            .collect::<Vec<_>>()
    };
    let productions = |source: &ParsedSource| {
        let mut rank = 0;
        let ranks: Vec<_> = source
            .cst()
            .tokens()
            .iter()
            .map(|token| {
                if token.class() == TokenClass::Token {
                    let current = rank;
                    rank += 1;
                    Some(current)
                } else {
                    None
                }
            })
            .collect();
        source
            .cst()
            .nodes()
            .iter()
            .map(|node| {
                let children: Vec<_> = node
                    .children()
                    .iter()
                    .filter_map(|child| match *child {
                        CstElement::Node(index) => Some(CstElement::Node(index)),
                        CstElement::Token(index) => ranks[index].map(CstElement::Token),
                    })
                    .collect();
                (node.production(), children)
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(tokens(&reparsed), tokens(parsed), "significant tokens");
    assert_eq!(
        productions(&reparsed),
        productions(parsed),
        "production tree"
    );
    assert_eq!(
        fsl_cst::format::format(&reparsed).expect("formats again"),
        formatted,
        "idempotent bytes"
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-003-AC-1", "FR-003-AC-3", "FR-003-AC-14", "TC-2784")]
    fn format_is_idempotent_on_the_seed_corpus() {
        let corpus = seed_corpus::corpus();
        assert!(!corpus.is_empty());
        for (name, source) in corpus {
            let parsed =
                parse_checked(&source).unwrap_or_else(|| panic!("seed {name} is admitted"));
            check_parsed(&parsed);
        }
        for seed in [b"".as_slice(), b"\x00\x01\x02\x03\x04", b"\xff\xfe"] {
            fuzz_fr_003_ac_14(seed);
        }
    }
}
