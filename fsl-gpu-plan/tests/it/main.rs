// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared-plan lowering and hardware parity.

mod lowering;
mod native_packed_abi;
#[path = "../../../tests/support/native_packed_layout_abi.rs"]
mod shared_native_packed_layout_abi;
