// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original immutable checked graph retains its scope/environment field.

use ix_trace_rs::implements;

impl filament_semantic_value::relationship_extent::TypeEnvironmentOwner
    for super::SourceCheckedGraph
{
    #[implements("FR-226-AC-13")]
    fn type_environment(&self) -> &filament_semantic_value::declaration::TypeEnvironment {
        self.checked().scope().types()
    }
}
