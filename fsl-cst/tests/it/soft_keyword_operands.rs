// SPDX-License-Identifier: AGPL-3.0-or-later
//! Names that spell or start with the keyword of a guarded `Primary` or
//! `CollectionCall` alternative (QSL-4242): a non-reserved name stays an
//! ordinary operand, and a bare keyword keeps its refusal.
use fsl_cst::{CstElement, SyntaxLimits, ParsedSource, Production};
use fsl_foundation::SourceIdentity;

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\nprofile Complete = \"filament.value.complete/v1\";\n";

fn parse(body: &str) -> ParsedSource {
    let text =
        format!("{HEADER}function f using Complete (x: Integer): Boolean pure {{ {body} }}\n");
    let context = fsl_cst::ParserContext::new();
    fsl_cst::parse(
        &context,
        SourceIdentity {
            authority: "test".into(),
            identity: "test:soft-keyword".into(),
        },
        "soft.native",
        text.as_bytes(),
        SyntaxLimits::default(),
    )
    .expect("within the default ceilings")
}

fn productions(parsed: &ParsedSource) -> Vec<Production> {
    let cst = parsed.cst();
    let mut found = Vec::new();
    let mut stack = vec![cst.root()];
    while let Some(node) = stack.pop() {
        found.push(node.production());
        for child in node.children() {
            if let CstElement::Node(index) = child {
                stack.push(&cst.nodes()[*index]);
            }
        }
    }
    found
}

/// Names that are not reserved words parse as plain operands and member
/// reads, never as a collection, map, population or lookup form.
#[test]
fn non_reserved_names_stay_plain_operands() {
    let forbidden = [
        Production::CollectionCall,
        Production::CollectionValue,
        Production::MapValue,
        Production::MapEntry,
        Production::PopulationCall,
    ];
    for body in [
        "only",
        "only = x",
        "mapper + sizeOf",
        "counter and summary",
        "x.size = x.count",
        "x.map",
        "x.only",
    ] {
        let parsed = parse(body);
        assert!(parsed.is_admissible(), "{body}: {:?}", parsed.diagnostics());
        let found = productions(&parsed);
        for production in forbidden {
            assert!(!found.contains(&production), "{body}: {production:?}");
        }
        assert!(
            String::from_utf8_lossy(&parsed.cst().render()).contains(body),
            "{body}: the tree renders its source"
        );
    }
}

/// A bare keyword is still refused, with the message it had before the guards
/// (identical on main).
#[test]
fn bare_keywords_keep_their_refusal() {
    for (word, expected) in [
        ("map", "expected `(` or `[`"),
        ("size", "expected `(`"),
        ("count", "expected `(` or `<`"),
    ] {
        let parsed = parse(word);
        assert!(!parsed.is_admissible(), "{word}");
        assert!(
            parsed
                .diagnostics()
                .iter()
                .any(|diagnostic| diagnostic.message == *expected),
            "{word}: {:?}",
            parsed
                .diagnostics()
                .iter()
                .map(|diagnostic| &diagnostic.message)
                .collect::<Vec<_>>()
        );
    }
}
