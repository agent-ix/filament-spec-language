// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete correspondence package bytes retained before the identity move.

use ix_trace_rs::trace;

#[trace("FR-093-CON-2", "FR-400-AC-14", "FSpec-FR-322-AC-553")]
#[test]
fn correspondence_preserves_checked_owner_bytes() {
    mod old {
        include!("../checked_owner_bytes/correspondence.rs");
    }
    let (package, _) = super::checked_correspondence_unit(
        false,
        "model M = \"test/orders\";\nfunction keep(): Boolean pure { true }\n",
    );
    super::super::emission::assert_checked_owner_bytes(&package, old::BYTES);
}
