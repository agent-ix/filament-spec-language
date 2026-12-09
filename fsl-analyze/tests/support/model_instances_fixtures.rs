// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures of the model_instances tests that other binaries use. A binary that does not hold those tests loads this file as `crate::model_instances`.

use filament_checked::key::DeclarationKey;
use serde_json::json;
use serde_json::Value as Json;

pub(crate) const PACKAGE: &str = "test/things";

pub(crate) fn ident(suffix: &str) -> String {
    format!("ix://{PACKAGE}/{suffix}")
}

pub(crate) fn key(suffix: &str) -> DeclarationKey {
    DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident(suffix),
    }
}

/// `reference` with `identity` as its written identity.
pub(crate) fn with_identity(mut reference: Json, identity: &str) -> Json {
    reference["identity"] = json!(identity);
    reference
}

/// `reference` as graph evidence writes it: FSpec FR-181 typed canonical
/// form, whose identity is the lowercase hex of the key's UTF-8 bytes.
pub(crate) fn typed_key(mut reference: Json) -> Json {
    let identity = reference["identity"].as_str().expect("an identity");
    reference["identity"] = json!(hex_key(identity));
    reference
}

/// The lowercase hex of `key`'s UTF-8 bytes.
pub(crate) fn hex_key(key: &str) -> String {
    key.bytes().map(|byte| format!("{byte:02x}")).collect()
}
