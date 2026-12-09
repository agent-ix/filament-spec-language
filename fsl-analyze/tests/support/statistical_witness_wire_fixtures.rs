// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures of the statistical_witness_wire tests that other binaries use. A binary that does not hold those tests loads this file as `crate::statistical_witness_wire`.

use crate::provider_schema_support::assert_valid;
use crate::provider_schema_support::provider_definition;
use serde_json::Value;

/// `witness` is admitted by FSpec's `SampledWitness`, receivers included.
pub(crate) fn assert_schema_admits(witness: &Value) {
    assert_valid(
        &provider_definition("SampledWitness"),
        witness,
        "the written witness",
    );
}
