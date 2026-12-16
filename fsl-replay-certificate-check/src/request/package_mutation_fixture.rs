// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
//! Deliberate raw package mutations shared by genuine admission controls.

use fsl_replay_base::request::ReplayPackage;

/// Deliberately mutate an unadmitted input document for decoder/admission controls.
#[cfg(test)]
pub(crate) fn mutate_raw_package(
    package: &ReplayPackage,
    mutate: impl FnOnce(&mut serde_json::Value),
) -> ReplayPackage {
    let mut value: serde_json::Value = serde_json::from_slice(package.bytes()).unwrap();
    mutate(&mut value);
    let bytes = serde_json::to_vec(&value).unwrap();
    let document = filament_canonical::read(&bytes, u64::MAX).unwrap();
    let bytes =
        filament_canonical::to_vec(&document.root(), filament_canonical::Limits::new(u64::MAX))
            .unwrap();
    ReplayPackage::read(&bytes, u64::MAX).unwrap()
}
