// SPDX-License-Identifier: AGPL-3.0-or-later
//! Kernel identities the planner unit tests build, under the fixed wire
//! limits the planner's context-free readers share.

use filament_exact::{
    Bounds, Cancel, EffectiveId, Identifier, NodeKey, Origin, OriginalDeclarationKey, PathSegment,
    Role, Stop, StorageBudget, StorageClass,
};
use fsl_eval::simulation::model::ReferenceExecution;

/// Fresh bounded execution with the test's live workspace ceiling.
pub(crate) fn execution(storage_bytes: u64) -> ReferenceExecution {
    let bounds = Bounds::new(
        fsl_replay_base::test_support::scalar_limits(),
        Cancel::new(),
    );
    let storage = StorageBudget::new(StorageClass::Workspace, storage_bytes);
    ReferenceExecution::new(&bounds, &storage)
}

/// The fixed wire bounds and storage owner of the planner's readers.
pub(crate) fn wire() -> (&'static Bounds, &'static StorageBudget) {
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    (bounds, storage)
}

/// A node key, preserving the kernel's refusal when it cannot admit the identity.
pub(crate) fn try_node(
    package: &str,
    path: Vec<PathSegment>,
    ordinal: u64,
) -> Result<NodeKey, Stop> {
    let (bounds, storage) = wire();
    NodeKey::construct(package.to_owned(), path, ordinal, bounds, storage)
}

/// A node key the kernel admits.
pub(crate) fn node_key(package: &str, path: Vec<PathSegment>, ordinal: u64) -> NodeKey {
    try_node(package, path, ordinal).expect("the fixture node key is admitted")
}

/// The occurrence `role#ordinal`.
pub(crate) fn origin(role: &str, ordinal: u64) -> Origin {
    let (bounds, storage) = wire();
    let role = Role::construct(role.to_owned(), bounds, storage).expect("an admitted role");
    Origin::construct(role, ordinal, bounds, storage).expect("an admitted origin")
}

/// The effective identity of the root declaration `node` of `package`.
pub(crate) fn effective(package: &str, node: &str) -> EffectiveId {
    let (bounds, storage) = wire();
    let original =
        OriginalDeclarationKey::construct(package.to_owned(), node.to_owned(), bounds, storage)
            .expect("an admitted declaration key");
    EffectiveId::construct(None, original, bounds, storage).expect("an admitted identity")
}

/// An admitted lexical identifier.
pub(crate) fn identifier(name: &str) -> Identifier {
    let (bounds, storage) = wire();
    Identifier::construct(name.to_owned(), bounds, storage).expect("an admitted identifier")
}

/// The canonical structural spelling of `node`.
pub(crate) fn display(node: &NodeKey) -> String {
    let (bounds, storage) = wire();
    node.to_identity_text(bounds, storage)
        .expect("a rendered node")
        .as_str()
        .to_owned()
}
