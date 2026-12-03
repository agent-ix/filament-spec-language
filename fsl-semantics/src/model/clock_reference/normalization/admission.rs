// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original population-scope resolution with caller admission at each step.

use ix_trace_rs::implements;

use super::{fault, DeclarationKey, DeclarationScope, InternalFault, SourceDeclarations};
use crate::model::object_environment::ReferenceOriginProjectionError as Error;
use filament_exact::{IntegerDecimalBudget, NodeKey, NodePathIter};
use fsl_foundation::node_wire::{project_node_key, NodeIdentitySink};
use std::convert::Infallible;

pub(super) trait Access {
    type Error;
    fn work(&mut self, units: u64) -> Result<(), Self::Error>;
    fn text(&mut self, left: &str, right: &str) -> Result<bool, Self::Error>;
    fn node(&mut self, left: &NodeKey, right: &NodeKey) -> Result<bool, Self::Error>;
    fn copy(&mut self, text: &str) -> Result<String, Self::Error>;
    fn join(&mut self, parts: &[&str]) -> Result<String, Self::Error>;
    fn suffix<'a>(&mut self, text: &'a str, prefix: &str) -> Result<Option<&'a str>, Self::Error>;
}

pub(super) struct Plain;
impl Access for Plain {
    type Error = Infallible;
    fn work(&mut self, _: u64) -> Result<(), Infallible> {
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

pub(super) struct Funded<'a, B: ?Sized>(pub(super) &'a mut B);
impl<B: IntegerDecimalBudget + ?Sized> Access for Funded<'_, B> {
    type Error = Error;
    fn work(&mut self, units: u64) -> Result<(), Error> {
        self.0.work(units).map_err(|_| Error::Denied)
    }
    fn text(&mut self, left: &str, right: &str) -> Result<bool, Error> {
        let (mut left, mut right) = (left.bytes(), right.bytes());
        loop {
            self.work(1)?;
            match (left.next(), right.next()) {
                (Some(left), Some(right)) if left == right => {}
                (None, None) => return Ok(true),
                _ => return Ok(false),
            }
        }
    }
    fn node(&mut self, left: &NodeKey, right: &NodeKey) -> Result<bool, Error> {
        Ok(compare_nodes(left, right, self.0)?.is_eq())
    }
    fn copy(&mut self, text: &str) -> Result<String, Error> {
        self.join(&[text])
    }
    fn join(&mut self, parts: &[&str]) -> Result<String, Error> {
        let mut bytes = 0usize;
        for part in parts {
            self.work(1)?;
            bytes = bytes.checked_add(part.len()).ok_or(Error::SizeOverflow)?;
        }
        self.work(u64::try_from(bytes).map_err(|_| Error::SizeOverflow)?)?;
        self.0.reserve(bytes).map_err(|_| Error::Denied)?;
        let mut text = String::new();
        text.try_reserve_exact(bytes)
            .map_err(|_| Error::Allocation { requested: bytes })?;
        for part in parts {
            text.push_str(part);
        }
        Ok(text)
    }
    fn suffix<'a>(&mut self, text: &'a str, prefix: &str) -> Result<Option<&'a str>, Error> {
        // The native byte-prefix comparison is bounded by this exact prefix.
        self.work(u64::try_from(prefix.len()).map_err(|_| Error::SizeOverflow)?)?;
        Ok(text.strip_prefix(prefix))
    }
}

struct NodeWork<'a, B: ?Sized> {
    budget: &'a mut B,
    structure: usize,
    text: usize,
}
impl<B: IntegerDecimalBudget + ?Sized> NodeIdentitySink for NodeWork<'_, B> {
    type Error = Error;
    fn visit(&mut self) -> Result<(), Error> {
        self.budget.work(1).map_err(|_| Error::Denied)?;
        self.structure = self.structure.checked_add(2).ok_or(Error::SizeOverflow)?;
        Ok(())
    }
    fn begin_object(&mut self) -> Result<(), Error> {
        Ok(())
    }
    fn name(&mut self, _: &'static str) -> Result<(), Error> {
        Ok(())
    }
    fn ordinal(&mut self, _: u64) -> Result<(), Error> {
        Ok(())
    }
    fn text(&mut self, text: &str) -> Result<(), Error> {
        self.text = self
            .text
            .checked_add(text.len())
            .ok_or(Error::SizeOverflow)?;
        Ok(())
    }
    fn begin_array(&mut self) -> Result<(), Error> {
        Ok(())
    }
    fn end_array(&mut self) -> Result<(), Error> {
        Ok(())
    }
    fn end_object(&mut self) -> Result<(), Error> {
        Ok(())
    }
    fn push_path<'p>(
        &mut self,
        stack: &mut Vec<NodePathIter<'p>>,
        path: NodePathIter<'p>,
    ) -> Result<(), Error> {
        self.budget.work(1).map_err(|_| Error::Denied)?;
        let required = stack
            .len()
            .checked_add(1)
            .and_then(|n| n.checked_mul(std::mem::size_of::<NodePathIter<'p>>()))
            .ok_or(Error::SizeOverflow)?;
        if stack.len() == stack.capacity() {
            self.budget.reserve(required).map_err(|_| Error::Denied)?;
            stack.try_reserve_exact(1).map_err(|_| Error::Allocation {
                requested: required,
            })?;
        }
        stack.push(path);
        Ok(())
    }
}
fn node_work<B: IntegerDecimalBudget + ?Sized>(
    node: &NodeKey,
    budget: &mut B,
) -> Result<usize, Error> {
    let mut sink = NodeWork {
        budget,
        structure: 0,
        text: 0,
    };
    project_node_key(node, &mut sink)?;
    // Pinned native NodeKey comparison may revisit a structural descendant;
    // this is the same admitted structural bound used by native frame keys.
    sink.structure
        .checked_mul(
            sink.structure
                .checked_add(sink.text)
                .ok_or(Error::SizeOverflow)?,
        )
        .ok_or(Error::SizeOverflow)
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
            access.work(1)?;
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
        access.work(1)?;
        if access.text(&candidate.package, package)? && access.text(&candidate.node, node)? {
            return Ok(Some(scope));
        }
    }
    for scope in source.model_scopes.values() {
        access.work(1)?;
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
        access.work(1)?;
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
        access.work(1)?;
        if declaration(candidate, key, access)? {
            return Ok(Ok(copy_scope(scope, access)?));
        }
    }
    for (package, (authority, identity)) in &source.namespaces {
        access.work(1)?;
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

pub(super) fn compare_nodes<B: IntegerDecimalBudget + ?Sized>(
    left: &NodeKey,
    right: &NodeKey,
    budget: &mut B,
) -> Result<std::cmp::Ordering, Error> {
    let left_work = node_work(left, budget)?;
    let right_work = node_work(right, budget)?;
    let units = left_work
        .checked_add(right_work)
        .ok_or(Error::SizeOverflow)?;
    budget
        .work(u64::try_from(units).map_err(|_| Error::SizeOverflow)?)
        .map_err(|_| Error::Denied)?;
    Ok(left.cmp(right))
}
