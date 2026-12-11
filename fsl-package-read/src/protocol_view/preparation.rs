// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original control-path construction under the preparation caller.

use super::*;
use crate::reader_protocol_projection::{AdmissionStopped, ReaderProvision};
use ix_trace_rs::implements;

pub(crate) enum ControlSiteFailure {
    View(ViewRefusal),
    Admission(AdmissionStopped),
}
impl From<AdmissionStopped> for ControlSiteFailure {
    #[implements("FR-226-AC-13")]
    fn from(original: AdmissionStopped) -> Self {
        Self::Admission(original)
    }
}
impl From<ViewRefusal> for ControlSiteFailure {
    #[implements("FR-226-AC-13")]
    fn from(original: ViewRefusal) -> Self {
        Self::View(original)
    }
}

pub(super) struct Admission<'a>(pub(super) Option<&'a dyn ReaderProvision>);
impl Admission<'_> {
    #[implements("FR-226-AC-13")]
    fn work(&self, units: usize) -> Result<(), ControlSiteFailure> {
        if let Some(caller) = self.0 {
            caller.work(units)?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn same(
        &self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<bool, ControlSiteFailure> {
        self.work(1)?;
        match self.0 {
            Some(caller) => Ok(caller.compare_ids(left, right)?.is_eq()),
            None => Ok(left == right),
        }
    }
    #[implements("FR-226-AC-13")]
    fn text_equal(&self, left: &str, right: &str) -> Result<bool, ControlSiteFailure> {
        self.work(left.len())?;
        self.work(right.len())?;
        Ok(left == right)
    }
    #[implements("FR-226-AC-13")]
    fn id_copy(&self, original: &CheckedNodeId) -> Result<CheckedNodeId, ControlSiteFailure> {
        match self.0 {
            Some(caller) => Ok(caller.copy_id(original)?),
            None => Ok(original.clone()),
        }
    }
    #[implements("FR-226-AC-13")]
    fn missing(
        &self,
        node: &CheckedNodeId,
        member: &'static str,
    ) -> Result<ViewRefusal, ControlSiteFailure> {
        Ok(ViewRefusal::MissingMember {
            node: self.id_copy(node)?,
            member,
        })
    }
    #[implements("FR-226-AC-13")]
    fn malformed(
        &self,
        node: &CheckedNodeId,
        member: &'static str,
    ) -> Result<ViewRefusal, ControlSiteFailure> {
        Ok(ViewRefusal::MalformedMember {
            node: self.id_copy(node)?,
            member,
        })
    }
    #[implements("FR-226-AC-13")]
    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), ControlSiteFailure> {
        self.work(1)?;
        if let Some(caller) = self.0 {
            caller.storage(std::mem::size_of::<T>())?;
            caller.allocation(values.try_reserve_exact(1))?;
        }
        values.push(value);
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn text(&self, original: &str) -> Result<String, ControlSiteFailure> {
        self.work(original.len())?;
        if let Some(caller) = self.0 {
            caller.storage(original.len())?;
            let mut copied = String::new();
            caller.allocation(copied.try_reserve_exact(original.len()))?;
            copied.push_str(original);
            Ok(copied)
        } else {
            Ok(original.to_owned())
        }
    }
    #[implements("FR-226-AC-13")]
    fn path(&self, original: &[String]) -> Result<Vec<String>, ControlSiteFailure> {
        let mut copied = Vec::new();
        for text in original {
            let text = self.text(text)?;
            self.push(&mut copied, text)?;
        }
        Ok(copied)
    }
    #[implements("FR-226-AC-13")]
    fn binding<'a>(
        &self,
        terms: &'a [CheckedTerm],
        name: &str,
    ) -> Result<Option<&'a CheckedTerm>, ControlSiteFailure> {
        super::binding_member_with(terms, name, &mut |units| self.work(units))
    }

    #[implements("FR-226-AC-13")]
    fn required<'a>(
        &self,
        node: &'a Node,
        name: &'static str,
    ) -> Result<&'a CheckedTerm, ControlSiteFailure> {
        if let CheckedTerm::Application { arguments, .. } = &node.body {
            if let Some(value) = self.binding(arguments, name)? {
                return Ok(value);
            }
        }
        Err(self.missing(&node.node_id, name)?.into())
    }
    #[implements("FR-226-AC-13")]
    fn members<'a>(
        &self,
        node: &Node,
        name: &'static str,
        term: &'a CheckedTerm,
    ) -> Result<&'a [CheckedTerm], ControlSiteFailure> {
        match term {
            CheckedTerm::Aggregate { members, .. } => Ok(members),
            _ => Err(self.malformed(&node.node_id, name)?.into()),
        }
    }
    #[implements("FR-226-AC-13")]
    fn single<'a>(
        &self,
        node: &'a Node,
        name: &'static str,
    ) -> Result<&'a CheckedNodeId, ControlSiteFailure> {
        match reference(self.required(node, name)?) {
            Some(id) => Ok(id),
            None => Err(self.malformed(&node.node_id, name)?.into()),
        }
    }
    #[implements("FR-226-AC-13")]
    fn optional<'a>(
        &self,
        node: &'a Node,
        name: &'static str,
    ) -> Result<Option<&'a CheckedTerm>, ControlSiteFailure> {
        match self.members(node, name, self.required(node, name)?)? {
            [] => Ok(None),
            [one] => Ok(Some(one)),
            _ => Err(self.malformed(&node.node_id, name)?.into()),
        }
    }
    #[implements("FR-226-AC-13")]
    pub(super) fn operation(&self, node: &Node) -> Result<ControlOperation, ControlSiteFailure> {
        let CheckedTerm::Application { operation, .. } = &node.body else {
            return Err(self.missing(&node.node_id, "operation")?.into());
        };
        let read = match operation.read() {
            Ok(read) => read,
            Err(_) => return Err(self.missing(&node.node_id, "operation")?.into()),
        };
        let Some(CheckedOperationMember::ProfileOperator {
            operator: Some(operator),
        }) = read.member
        else {
            return Err(self.missing(&node.node_id, "operator")?.into());
        };
        self.work(operator.len())?;
        match ControlOperation::from_wire(operator) {
            Some(operation) => Ok(operation),
            None => Err(self.malformed(&node.node_id, "operator")?.into()),
        }
    }
    #[implements("FR-226-AC-13")]
    pub(super) fn records<'a>(
        &self,
        node: &'a Node,
        name: &'static str,
    ) -> Result<Vec<(&'a str, &'a CheckedNodeId)>, ControlSiteFailure> {
        let mut records = Vec::new();
        for record in self.members(node, name, self.required(node, name)?)? {
            let CheckedTerm::Aggregate { members, .. } = record else {
                return Err(self.malformed(&node.node_id, name)?.into());
            };
            let label = self.binding(members, "label")?.and_then(text);
            let body = self.binding(members, "body")?.and_then(reference);
            let Some(record) = label.zip(body) else {
                return Err(self.malformed(&node.node_id, name)?.into());
            };
            self.push(&mut records, record)?;
        }
        Ok(records)
    }
    #[implements("FR-226-AC-13")]
    pub(super) fn children<'a>(
        &self,
        node: &'a Node,
    ) -> Result<Vec<&'a CheckedNodeId>, ControlSiteFailure> {
        let mut held = Vec::new();
        let operation = self.operation(node)?;
        match operation {
            ControlOperation::Sequence => {
                for term in self.members(node, "children", self.required(node, "children")?)? {
                    let Some(id) = reference(term) else {
                        return Err(self.malformed(&node.node_id, "children")?.into());
                    };
                    self.push(&mut held, id)?;
                }
            }
            ControlOperation::Choice | ControlOperation::Parallel => {
                let member = if operation == ControlOperation::Choice {
                    "cases"
                } else {
                    "branches"
                };
                for (_, body) in self.records(node, member)? {
                    self.push(&mut held, body)?;
                }
            }
            ControlOperation::Repeat => {
                self.push(&mut held, self.single(node, "body")?)?;
                if let Some(term) = self.optional(node, "exhausted")? {
                    let Some(id) = reference(term) else {
                        return Err(self.malformed(&node.node_id, "exhausted")?.into());
                    };
                    self.push(&mut held, id)?;
                }
            }
            ControlOperation::Await => {
                self.push(&mut held, self.single(node, "event")?)?;
                self.push(&mut held, self.single(node, "then")?)?;
                self.push(&mut held, self.single(node, "timeout")?)?;
            }
            _ => {}
        }
        Ok(held)
    }
}

/// Same original ancestry, labels, layout order and duplicate-control refusal.
#[implements("FR-226-AC-13")]
pub(super) fn control_site_path_using(
    package: &CheckedPackageV2,
    protocol: &str,
    control: &CheckedNodeId,
    caller: Option<&dyn ReaderProvision>,
) -> Result<Vec<String>, ControlSiteFailure> {
    let mut selected = None;
    walk_control_site_paths_using(package, protocol, control, caller, &mut |id, path, paid| {
        if paid.same(id, control)? {
            selected = Some(paid.path(path)?);
        }
        Ok(())
    })?;
    match selected {
        Some(path) => Ok(path),
        None => Err(Admission(caller).missing(control, "run")?.into()),
    }
}

pub(super) fn control_site_paths(
    package: &CheckedPackageV2,
    protocol: &str,
    locus: &CheckedNodeId,
) -> Result<BTreeMap<CheckedNodeId, Vec<String>>, ControlSiteFailure> {
    let mut paths = BTreeMap::new();
    walk_control_site_paths_using(package, protocol, locus, None, &mut |id, path, _| {
        paths.insert(id.clone(), path.to_vec());
        Ok(())
    })?;
    Ok(paths)
}

#[implements("FR-226-AC-13")]
fn walk_control_site_paths_using(
    package: &CheckedPackageV2,
    protocol: &str,
    control: &CheckedNodeId,
    caller: Option<&dyn ReaderProvision>,
    visit: &mut impl FnMut(&CheckedNodeId, &[String], &Admission<'_>) -> Result<(), ControlSiteFailure>,
) -> Result<(), ControlSiteFailure> {
    let paid = Admission(caller);
    let existing = caller.is_none().then(|| Index::new(package));
    let mut clause = None;
    for node in &package.resolved_graph().nodes {
        paid.work(1)?;
        if package.node_kind(&node.node_id)
            != Some(CheckedNodeKind::Protocol(ProtocolForm::ProtocolClause))
        {
            continue;
        }
        let named = match node.declaration.as_ref() {
            Some(declaration) if declaration.qualified_name.len() == 1 => {
                paid.text_equal(&declaration.qualified_name[0], protocol)?
            }
            _ => false,
        };
        if named {
            if clause.is_some() {
                return Err(paid.malformed(control, "protocol")?.into());
            }
            clause = Some(node);
        }
    }
    let Some(clause) = clause else {
        return Err(paid.missing(control, "protocol")?.into());
    };
    let mut pending = Vec::new();
    paid.push(&mut pending, (paid.single(clause, "run")?, Vec::new()))?;
    let mut ordinary_seen = BTreeSet::new();
    let mut paid_seen: Vec<&CheckedNodeId> = Vec::new();
    while let Some((id, mut path)) = pending.pop() {
        paid.work(1)?;
        let duplicate = match caller {
            None => !ordinary_seen.insert(id),
            Some(_) => {
                let mut duplicate = false;
                for previous in &paid_seen {
                    if paid.same(previous, id)? {
                        duplicate = true;
                        break;
                    }
                }
                if !duplicate {
                    paid.push(&mut paid_seen, id)?;
                }
                duplicate
            }
        };
        if duplicate {
            return Err(paid.malformed(&clause.node_id, "run")?.into());
        }
        let node = match &existing {
            Some(index) => index
                .target(&clause.node_id, "run", id)
                .map_err(ControlSiteFailure::View)?,
            None => {
                let mut found = None;
                for node in &package.resolved_graph().nodes {
                    if paid.same(&node.node_id, id)? {
                        found = Some(node);
                        break;
                    }
                }
                match found {
                    Some(node) => node,
                    None => return Err(paid.missing(&clause.node_id, "run")?.into()),
                }
            }
        };
        let Some(declared) = node.declaration.as_ref() else {
            return Err(paid.missing(id, "declaration.qualified_name")?.into());
        };
        if declared.qualified_name.len() < 3
            || !paid.text_equal(&declared.qualified_name[0], protocol)?
            || !paid.text_equal(&declared.qualified_name[1], "run")?
        {
            return Err(paid.malformed(id, "declaration.qualified_name")?.into());
        }
        let Some(own) = declared.qualified_name.last() else {
            return Err(paid.missing(id, "declaration.qualified_name")?.into());
        };
        let own = paid.text(own)?;
        paid.push(&mut path, own)?;
        visit(id, &path, &paid)?;
        let operation = paid.operation(node)?;
        match operation {
            ControlOperation::Parallel | ControlOperation::Choice => {
                let member = if operation == ControlOperation::Parallel {
                    "branches"
                } else {
                    "cases"
                };
                for (label, body) in paid.records(node, member)?.into_iter().rev() {
                    let mut held = paid.path(&path)?;
                    let label = paid.text(label)?;
                    paid.push(&mut held, label)?;
                    paid.push(&mut pending, (body, held))?;
                }
            }
            _ => {
                for child in paid.children(node)?.into_iter().rev() {
                    let held = paid.path(&path)?;
                    paid.push(&mut pending, (child, held))?;
                }
            }
        }
    }
    Ok(())
}
