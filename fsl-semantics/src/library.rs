// SPDX-License-Identifier: AGPL-3.0-or-later
//! Explicit facade for ADR-041 rank-2 library paths.

pub use fsl_semantics_library::library::{
    check_migration, resolve_libraries, ImportDeclaration, ImportPath, ImportView,
    InvalidLibraryName, LibraryCause, LibraryLock, LibraryMigration, LibraryName, LibraryPackage,
    LibraryRefusal, RefusalClass,
};

pub mod bundle {
    pub use fsl_semantics_library::library::bundle::{
        link_bundle, BundleRefusal, CapabilityId, CompleteBundle, Definition, DefinitionCatalog,
        DefinitionConflict, DefinitionRole, ExtensionDefinitionSource, Facet, LinkedBundle,
        PackageError, PackageLimitKind, ReaderAuthority, ResolutionCause, ResolvedPackageLimits,
    };
}

pub mod extension {
    pub use fsl_semantics_library::library::extension::{
        Clause, ConflictKind, ConflictWith, CoreVocabulary, ExtensionCause, ExtensionRefusal,
        HeldExtension, HeldExtensions, MissingMember, Production, SelectedDefinitions,
    };
}

pub mod profile_closure {
    pub use fsl_semantics_library::library::profile_closure::{
        profile_identity_kind, resolve_profile_closure, resolve_registered_profile, ProfileClosure,
        ProfileClosureRefusal, ProfileIdentityKind,
    };
}
