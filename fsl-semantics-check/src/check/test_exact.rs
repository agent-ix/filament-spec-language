// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared test fixtures: one roomy execution context per test thread, and the
//! kernel values tests build under it through the kernel's public bounded
//! constructors. Append-only; add a helper here only when no module already
//! has it.

use filament_exact::{Bounds, Identifier, NodeKey, PathSegment, Stop, StorageBudget};

use crate::check::exact_ops::Exact;
use crate::check::stage_exec::StageExec;

thread_local! {
    static EXEC: &'static StageExec = Box::leak(Box::new(StageExec::roomy()));
}

/// The test thread's roomy execution context.
pub(crate) fn exec() -> &'static StageExec {
    EXEC.with(|exec| *exec)
}

/// Bounded arithmetic under the test thread's roomy context.
pub(crate) fn exact() -> Exact<'static> {
    let exec = exec();
    Exact::new(exec.bounds(), exec.storage())
}

/// Bounds of the test thread's roomy context.
pub(crate) fn bounds() -> &'static Bounds {
    exec().bounds()
}

/// Storage of the test thread's roomy context.
pub(crate) fn storage() -> &'static StorageBudget {
    exec().storage()
}

/// The identifier `name`, admitted under the roomy context.
pub(crate) fn identifier(name: &str) -> Identifier {
    Identifier::construct(name.to_owned(), bounds(), storage()).expect("an admissible fixture identifier")
}

/// The node key `(package, path, ordinal)`, admitted under the roomy context.
pub(crate) fn node_key_of(
    package: &str,
    path: Vec<PathSegment>,
    ordinal: u64,
) -> Result<NodeKey, Stop> {
    NodeKey::construct(package.to_owned(), path, ordinal, bounds(), storage())
}

/// The origin `(role, ordinal)`, admitted under the roomy context.
pub(crate) fn origin(role: &str, ordinal: u64) -> filament_exact::Origin {
    let role = filament_exact::Role::construct(role.to_owned(), bounds(), storage())
        .expect("an admissible fixture role");
    filament_exact::Origin::construct(role, ordinal, bounds(), storage())
        .expect("an admissible fixture origin")
}

/// The original declaration key `(package, node)`, admitted under the roomy
/// context.
pub(crate) fn original_key(package: &str, node: &str) -> filament_exact::OriginalDeclarationKey {
    filament_exact::OriginalDeclarationKey::construct(
        package.to_owned(),
        node.to_owned(),
        bounds(),
        storage(),
    )
    .expect("an admissible fixture declaration key")
}

/// The effective id of `(package, node)` under `owner`, admitted under the
/// roomy context.
pub(crate) fn effective_id(
    owner: Option<&filament_exact::EffectiveId>,
    package: &str,
    node: &str,
) -> filament_exact::EffectiveId {
    filament_exact::EffectiveId::construct(owner, original_key(package, node), bounds(), storage())
        .expect("an admissible fixture effective id")
}
