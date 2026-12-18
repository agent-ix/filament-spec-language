// SPDX-License-Identifier: AGPL-3.0-or-later

use std::collections::{BTreeMap, BTreeSet};

use filament_contract_model::{CheckedNodeId, CheckedNodeKind, CheckedTerm};

use super::{ProjectionResult, Reader};

#[derive(Default)]
pub(super) struct Reads {
    pub(super) parameters: BTreeMap<CheckedNodeId, BTreeSet<Vec<String>>>,
    fields: BTreeMap<CheckedNodeId, BTreeSet<String>>,
}

impl Reads {
    pub(super) fn reads_field(&self, owner: &CheckedNodeId, name: &str) -> bool {
        self.fields
            .get(owner)
            .is_some_and(|fields| fields.contains(name))
    }

    /// A guard can name a Boolean parameter directly. Its node body only
    /// declares the parameter's name and level, so walk the guard reference
    /// before looking through any expression body.
    pub(super) fn collect_node<'a>(
        &mut self,
        reader: &mut Reader<'a, '_>,
        node: &'a CheckedNodeId,
    ) -> ProjectionResult<()> {
        reader.work(1)?;
        if reader.package.parameter_declaration(node).is_ok() {
            self.parameter(reader, node)
        } else {
            let term = reader.term(node)?;
            self.collect(reader, term)
        }
    }

    fn parameter(
        &mut self,
        reader: &mut Reader<'_, '_>,
        target: &CheckedNodeId,
    ) -> ProjectionResult<()> {
        reader.own(1)?;
        self.parameters
            .entry(target.clone())
            .or_default()
            .insert(Vec::new());
        Ok(())
    }

    pub(super) fn collect<'a>(
        &mut self,
        reader: &mut Reader<'a, '_>,
        term: &'a CheckedTerm,
    ) -> ProjectionResult<()> {
        reader.own(1)?;
        let mut pending = vec![term];
        let mut visited = BTreeSet::new();
        while let Some(term) = pending.pop() {
            reader.work(1)?;
            match term {
                CheckedTerm::Reference { target } if !visited.contains(target) => {
                    reader.own(1)?;
                    visited.insert(target);
                    if reader.package.parameter_declaration(target).is_ok() {
                        self.parameter(reader, target)?;
                    } else if matches!(
                        reader.package.node_kind(target),
                        Some(CheckedNodeKind::Expression(_) | CheckedNodeKind::Value(_))
                    ) {
                        pending.push(reader.term(target)?);
                    }
                }
                CheckedTerm::Application {
                    operation,
                    arguments,
                    ..
                } => {
                    if let Some((declaring, name)) = operation
                        .projection_field()
                        .map_err(|_| reader.unavailable())?
                    {
                        let first = arguments.first().ok_or_else(|| reader.unavailable())?;
                        if let Some((root, mut path)) = projection_parameter(reader, first)? {
                            let formal = reader
                                .package
                                .parameter_declaration(root)
                                .map_err(|_| reader.unavailable())?;
                            reader.own(1)?;
                            if formal.name.as_ref() == "self" {
                                let (owner, field) =
                                    path.first().copied().unwrap_or((declaring, name));
                                self.fields
                                    .entry(owner.clone())
                                    .or_default()
                                    .insert(field.to_owned());
                            } else {
                                path.push((declaring, name));
                                self.parameters.entry(root.clone()).or_default().insert(
                                    path.into_iter().map(|(_, name)| name.to_owned()).collect(),
                                );
                            }
                            continue;
                        }
                    }
                    reader.own(arguments.len())?;
                    pending.extend(arguments.iter().rev());
                }
                CheckedTerm::Aggregate { members, .. } => {
                    reader.own(members.len())?;
                    pending.extend(members.iter().rev());
                }
                CheckedTerm::Binding { value, .. } => pending.push(value),
                _ => {}
            }
        }
        Ok(())
    }
}

type Projection<'a> = (&'a CheckedNodeId, Vec<(&'a CheckedNodeId, &'a str)>);

#[ix_trace_rs::string_edge]
fn projection_parameter<'a>(
    reader: &mut Reader<'a, '_>,
    mut term: &'a CheckedTerm,
) -> ProjectionResult<Option<Projection<'a>>> {
    let mut visited = BTreeSet::new();
    let mut path = Vec::new();
    loop {
        reader.work(1)?;
        match term {
            CheckedTerm::Reference { target } => {
                if reader.package.parameter_declaration(target).is_ok() {
                    path.reverse();
                    return Ok(Some((target, path)));
                }
                if visited.contains(target) {
                    return Err(reader.unavailable());
                }
                reader.own(1)?;
                visited.insert(target);
                term = reader.term(target)?;
            }
            CheckedTerm::Application {
                operation,
                arguments,
                ..
            } => {
                if let Some(field) = operation
                    .projection_field()
                    .map_err(|_| reader.unavailable())?
                {
                    reader.own(1)?;
                    path.push(field);
                } else if !matches!(
                    operation.read().map_err(|_| reader.unavailable())?.identity,
                    "filament.op.model.deref" | "filament.op.state.pre" | "filament.op.state.post"
                ) {
                    return Ok(None);
                }
                term = arguments.first().ok_or_else(|| reader.unavailable())?;
            }
            _ => return Ok(None),
        }
    }
}
