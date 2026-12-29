// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-661: the one set of providers FSL links into itself.

use fsl_analyze::analyze::Engines;
use fsl_route::{RegistrationRefusal, Registry};

/// The engines FSL links, read by `analyze`'s default engine set and by
/// [`linked_registry`], so both name one set.
///
/// # Errors
/// Returns the registration failure of a linked engine descriptor.
pub fn linked_engines() -> Result<Engines, RegistrationRefusal> {
    Ok(Engines::fsl()?
        .with_native_model_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler)))
}

/// A registry holding exactly the descriptors of the engines FSL links into
/// itself. The `version` operation lists this registry's consumers when FSL
/// runs alone; a binary that links more providers builds its own.
///
/// # Errors
///
/// [`RegistrationRefusal`] when the registry's admission rules refuse an
/// engine's own descriptor.
pub fn linked_registry() -> Result<Registry, RegistrationRefusal> {
    let mut registry = Registry::new();
    for descriptor in linked_engines()?.registrations() {
        registry.register(descriptor.clone())?;
    }
    Ok(registry)
}
