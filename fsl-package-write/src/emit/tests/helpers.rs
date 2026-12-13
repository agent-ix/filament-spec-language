// SPDX-License-Identifier: AGPL-3.0-or-later
pub(super) fn package_identity(document: &[u8]) -> String {
    serde_json::from_slice::<serde_json::Value>(document)
        .ok()
        .and_then(|value| value["package"]["identity"].as_str().map(str::to_owned))
        .expect("the document declares its package identity")
}
