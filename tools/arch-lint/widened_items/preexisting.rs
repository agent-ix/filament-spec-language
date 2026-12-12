// SPDX-License-Identifier: AGPL-3.0-or-later
//! Evidence for a public signature carried through an extraction.
//!
//! Rows cannot choose their own history. Read the two source files from
//! the landed pre-cut tree and verify the original and current public path.

use std::fs;
use std::path::Path;
use std::process::Command;

use ix_trace_rs::implements;
use quote::ToTokens;
use serde::Deserialize;
use syn::{ImplItem, Item, Visibility};

const MAIN: &str = "af8e6be3ab727275ab56aae4583a6f8e498be866";
const SOURCE: &str = "fsl-replay/src/outcome.rs";
const ORIGINAL: &str = "fsl_replay::outcome::FormatOutcomeRefusal";
const MOVED: &str = "fsl_replay_outcome::outcome::FormatOutcomeRefusal";
const BOUND: &str =
    "OutcomeDocument::from_format<E> where for<'a> &'a E: Into<FormatOutcomeRefusal>";

/// A closed record of an item already public on main, not a widening.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PreexistingPublic {
    main: String,
    source: String,
    path: String,
    bound: String,
}

#[implements("FR-059-AC-25")]
fn main_source(root: &Path, path: &str) -> Result<String, String> {
    let output = Command::new("git")
        .current_dir(root)
        .args(["--no-replace-objects", "show", &format!("{MAIN}:{path}")])
        .output()
        .map_err(|error| error.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "cannot verify pre-existing API against {MAIN}:{path}"
        ));
    }
    String::from_utf8(output.stdout).map_err(|error| error.to_string())
}

fn parse(text: &str) -> Result<syn::File, String> {
    syn::parse_file(text).map_err(|error| error.to_string())
}

#[implements("FR-059-AC-25")]
fn public_module(source: &str) -> Result<bool, String> {
    Ok(parse(source)?.items.iter().any(|item| {
        matches!(item, Item::Mod(module) if module.ident == "outcome"
            && matches!(module.vis, Visibility::Public(_))
            && module.content.is_none() && !super::walk::test_only(&module.attrs))
    }))
}

#[implements("FR-059-AC-25")]
fn public_signature(source: &str) -> Result<bool, String> {
    let file = parse(source)?;
    let carrier = file.items.iter().any(|item| {
        matches!(item, Item::Struct(data) if data.ident == "FormatOutcomeRefusal"
            && matches!(data.vis, Visibility::Public(_)) && super::doc_hidden(&data.attrs)
            && !super::walk::test_only(&data.attrs))
    });
    Ok(carrier
        && file.items.iter().any(|item| {
            let Item::Impl(owner) = item else {
                return false;
            };
            owner.trait_.is_none()
                && owner.self_ty.to_token_stream().to_string() == "OutcomeDocument"
                && !super::walk::test_only(&owner.attrs)
                && owner.items.iter().any(|member| {
                    let ImplItem::Fn(function) = member else {
                        return false;
                    };
                    function.sig.ident == "from_format"
                        && matches!(function.vis, Visibility::Public(_))
                        && !super::walk::test_only(&function.attrs)
                        && function
                            .sig
                            .generics
                            .where_clause
                            .as_ref()
                            .is_some_and(|clause| {
                                clause.predicates.iter().any(|predicate| {
                                    predicate.to_token_stream().to_string().replace(' ', "")
                                        == "for<'a>&'aE:Into<FormatOutcomeRefusal>"
                                })
                            })
                })
        }))
}

impl PreexistingPublic {
    #[implements("FR-059-AC-25")]
    pub(super) fn verify(&self, root: &Path, facade: &str, item: &str) -> Result<(), String> {
        if facade != "fsl-replay"
            || item != MOVED
            || self.main != MAIN
            || self.source != SOURCE
            || self.path != ORIGINAL
            || self.bound != BOUND
        {
            return Err(format!(
                "{item}: unrecognized pre-existing public API evidence"
            ));
        }
        let read =
            |path: &str| fs::read_to_string(root.join(path)).map_err(|error| error.to_string());
        if !public_module(&main_source(root, "fsl-replay/src/lib.rs")?)?
            || !public_signature(&main_source(root, SOURCE)?)?
            || !public_module(&read("fsl-replay/src/lib.rs")?)?
            || !public_module(&read("fsl-replay-outcome/src/lib.rs")?)?
            || !public_signature(&read("fsl-replay-outcome/src/outcome.rs")?)?
        {
            return Err(format!("{item}: missing public module, hidden carrier or bound at {MAIN} or in the extraction"));
        }
        Ok(())
    }

    pub(super) fn original(&self) -> Vec<String> {
        super::segments(&self.path)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-059-AC-25")]
    fn preexisting_public_requires_the_actual_public_carrier_and_bound() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let source = main_source(&root, SOURCE).unwrap();
        assert!(public_signature(&source).unwrap());
        for changed in [
            source.replace(
                "pub struct FormatOutcomeRefusal",
                "pub(crate) struct FormatOutcomeRefusal",
            ),
            source.replace("FormatOutcomeRefusal", "Missing"),
            source.replace("#[doc(hidden)]", ""),
            source.replace("pub fn from_format", "fn from_format"),
            source.replace("Into<FormatOutcomeRefusal>", "Into<Other>"),
        ] {
            assert!(!public_signature(&changed).unwrap());
        }
        assert!(!public_module("mod outcome;").unwrap());
        assert!(!public_module("#[cfg(test)] pub mod outcome;").unwrap());
    }

    #[test]
    #[trace("FR-059-AC-25")]
    fn preexisting_public_rejects_retargeted_rows_and_unpinned_history() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut row = PreexistingPublic {
            main: MAIN.into(),
            source: SOURCE.into(),
            path: ORIGINAL.into(),
            bound: BOUND.into(),
        };
        row.verify(&root, "fsl-replay", MOVED).unwrap();
        assert!(row
            .verify(&root, "fsl-replay", "fsl_replay_outcome::outcome::Private")
            .is_err());
        row.main = "HEAD".into();
        assert!(row.verify(&root, "fsl-replay", MOVED).is_err());
        row.main = MAIN.into();
        row.bound.clear();
        assert!(row.verify(&root, "fsl-replay", MOVED).is_err());
    }
}
