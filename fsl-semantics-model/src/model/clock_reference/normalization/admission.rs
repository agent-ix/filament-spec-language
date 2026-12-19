// SPDX-License-Identifier: AGPL-3.0-or-later
//! Population-scope resolution, plain or polling the caller's cancellation
//! at each step with its copies reserved against the caller's storage.

use ix_trace_rs::implements;

use super::{fault, DeclarationKey, DeclarationScope, InternalFault, SourceDeclarations};
use filament_exact::{Bounds, Needed, NodeKey, PhysicalStop, Stop, StorageBudget, StorageLease};
use std::convert::Infallible;

pub(super) trait Access {
    type Error;
    fn work(&mut self) -> Result<(), Self::Error>;
    fn text(&mut self, left: &str, right: &str) -> Result<bool, Self::Error>;
    fn node(&mut self, left: &NodeKey, right: &NodeKey) -> Result<bool, Self::Error>;
    fn copy(&mut self, text: &str) -> Result<String, Self::Error>;
    fn join(&mut self, parts: &[&str]) -> Result<String, Self::Error>;
    fn suffix<'a>(&mut self, text: &'a str, prefix: &str) -> Result<Option<&'a str>, Self::Error>;
}

pub(super) struct Plain;
impl Access for Plain {
    type Error = Infallible;
    fn work(&mut self) -> Result<(), Infallible> {
        Ok(())
    }
    fn text(&mut self, left: &str, right: &str) -> Result<bool, Infallible> {
        Ok(left == right)
    }
    fn node(&mut self, left: &NodeKey, right: &NodeKey) -> Result<bool, Infallible> {
        Ok(left == right)
    }
    fn copy(&mut self, text: &str) -> Result<String, Infallible> {
        Ok(text.to_owned())
    }
    fn join(&mut self, parts: &[&str]) -> Result<String, Infallible> {
        Ok(parts.concat())
    }
    fn suffix<'a>(&mut self, text: &'a str, prefix: &str) -> Result<Option<&'a str>, Infallible> {
        Ok(text.strip_prefix(prefix))
    }
}

/// Cancellation polled at every step; one growing lease covers the copies
/// the resolution builds and is released when it returns.
pub(super) struct Bounded<'a> {
    bounds: &'a Bounds,
    lease: StorageLease,
}

impl<'a> Bounded<'a> {
    pub(super) fn new(bounds: &'a Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Ok(Self {
            bounds,
            lease: storage.reserve(0)?,
        })
    }
}

fn unrepresentable() -> Stop {
    Stop::Physical(PhysicalStop::Capacity {
        requested: Needed::Unrepresentable,
    })
}

impl Access for Bounded<'_> {
    type Error = Stop;
    fn work(&mut self) -> Result<(), Stop> {
        self.bounds.poll()
    }
    fn text(&mut self, left: &str, right: &str) -> Result<bool, Stop> {
        let (mut left, mut right) = (left.bytes(), right.bytes());
        loop {
            self.work()?;
            match (left.next(), right.next()) {
                (Some(left), Some(right)) if left == right => {}
                (None, None) => return Ok(true),
                _ => return Ok(false),
            }
        }
    }
    fn node(&mut self, left: &NodeKey, right: &NodeKey) -> Result<bool, Stop> {
        self.work()?;
        Ok(left == right)
    }
    fn copy(&mut self, text: &str) -> Result<String, Stop> {
        self.join(&[text])
    }
    fn join(&mut self, parts: &[&str]) -> Result<String, Stop> {
        let mut bytes = 0usize;
        for part in parts {
            self.work()?;
            bytes = bytes.checked_add(part.len()).ok_or_else(unrepresentable)?;
        }
        let total = u64::try_from(bytes)
            .ok()
            .and_then(|bytes| self.lease.bytes().checked_add(bytes))
            .ok_or_else(unrepresentable)?;
        self.lease.resize(total)?;
        let mut text = String::new();
        text.try_reserve_exact(bytes).map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: bytes,
            })
        })?;
        for part in parts {
            text.push_str(part);
        }
        Ok(text)
    }
    fn suffix<'a>(&mut self, text: &'a str, prefix: &str) -> Result<Option<&'a str>, Stop> {
        self.work()?;
        Ok(text.strip_prefix(prefix))
    }
}

fn declaration<C: Access>(
    left: &DeclarationKey,
    right: &DeclarationKey,
    access: &mut C,
) -> Result<bool, C::Error> {
    Ok(access.text(&left.package, &right.package)? && access.text(&left.node, &right.node)?)
}
fn copy_scope<C: Access>(
    scope: &DeclarationScope,
    access: &mut C,
) -> Result<DeclarationScope, C::Error> {
    match scope {
        DeclarationScope::Source {
            authority,
            identity,
            declaration,
        } => Ok(DeclarationScope::Source {
            authority: access.copy(authority)?,
            identity: access.copy(identity)?,
            declaration: access.copy(declaration)?,
        }),
        DeclarationScope::Model {
            identity,
            declaration,
        } => Ok(DeclarationScope::Model {
            identity: access.copy(identity)?,
            declaration: access.copy(declaration)?,
        }),
    }
}

pub(super) fn node_scope<'a, C: Access>(
    source: &'a SourceDeclarations,
    node: &NodeKey,
    access: &mut C,
) -> Result<Option<&'a DeclarationScope>, C::Error> {
    for scopes in [&source.node_scopes, &source.model_scopes] {
        for (candidate, scope) in scopes {
            access.work()?;
            if access.node(candidate, node)? {
                return Ok(Some(scope));
            }
        }
    }
    Ok(None)
}
#[implements("FR-226-AC-9", "FR-226-AC-13")]
pub(super) fn catalog<'a, C: Access>(
    source: &'a SourceDeclarations,
    key: &DeclarationKey,
    access: &mut C,
) -> Result<Option<&'a DeclarationScope>, C::Error> {
    catalog_parts(source, &key.package, &key.node, access)
}

#[implements("FR-226-AC-9", "FR-226-AC-13")]
pub(super) fn catalog_parts<'a, C: Access>(
    source: &'a SourceDeclarations,
    package: &str,
    node: &str,
    access: &mut C,
) -> Result<Option<&'a DeclarationScope>, C::Error> {
    for (candidate, scope) in &source.declarations {
        access.work()?;
        if access.text(&candidate.package, package)? && access.text(&candidate.node, node)? {
            return Ok(Some(scope));
        }
    }
    for scope in source.model_scopes.values() {
        access.work()?;
        if let DeclarationScope::Model {
            identity,
            declaration,
        } = scope
        {
            if access.text(identity, package)? && access.text(declaration, node)? {
                return Ok(Some(scope));
            }
        }
    }
    Ok(None)
}
pub(super) fn original<C: Access>(
    source: &SourceDeclarations,
    key: &DeclarationKey,
    access: &mut C,
) -> Result<Result<DeclarationKey, InternalFault>, C::Error> {
    for (package, identity) in &source.packages {
        access.work()?;
        if !access.text(package, &key.package)? {
            continue;
        }
        let prefix = access.join(&["ix://", &key.package, "/"])?;
        let Some(declaration) = access.suffix(&key.node, &prefix)? else {
            return Ok(Err(fault("source-key-belongs-to-its-declaring-package")));
        };
        return Ok(Ok(DeclarationKey {
            package: access.copy(identity)?,
            node: access.join(&["ix://", identity, "/", declaration])?,
        }));
    }
    Ok(Ok(DeclarationKey {
        package: access.copy(&key.package)?,
        node: access.copy(&key.node)?,
    }))
}
pub(super) fn scope<C: Access>(
    source: &SourceDeclarations,
    key: &DeclarationKey,
    access: &mut C,
) -> Result<Result<DeclarationScope, InternalFault>, C::Error> {
    for (candidate, scope) in &source.declarations {
        access.work()?;
        if declaration(candidate, key, access)? {
            return Ok(Ok(copy_scope(scope, access)?));
        }
    }
    for (package, (authority, identity)) in &source.namespaces {
        access.work()?;
        if !access.text(package, &key.package)? {
            continue;
        }
        let original = match original(source, key, access)? {
            Ok(original) => original,
            Err(fault) => return Ok(Err(fault)),
        };
        return Ok(Ok(DeclarationScope::Source {
            authority: access.copy(authority)?,
            identity: access.copy(identity)?,
            declaration: original.node,
        }));
    }
    Ok(Ok(DeclarationScope::Model {
        identity: access.copy(&key.package)?,
        declaration: access.copy(&key.node)?,
    }))
}
pub(super) fn population<C: Access>(
    source: &SourceDeclarations,
    key: &DeclarationKey,
    node: Option<&NodeKey>,
    access: &mut C,
) -> Result<Result<DeclarationScope, InternalFault>, C::Error> {
    if let Some(node) = node {
        if let Some(scope) = node_scope(source, node, access)? {
            return Ok(Ok(copy_scope(scope, access)?));
        }
    }
    if let Some(scope) = catalog(source, key, access)? {
        return Ok(Ok(copy_scope(scope, access)?));
    }
    scope(source, key, access)
}
