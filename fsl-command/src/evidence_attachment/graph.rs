// SPDX-License-Identifier: AGPL-3.0-or-later
//! Closed attachment graph admission, original joins and discharge.

use filament_canonical::{Encode, Error, Node, NodeRef, Sink, Writer};
use ix_trace_rs::implements;

use super::provision::{ProvisionKind, Provision};
use super::{
    ArtifactMember, AttachmentBindingCause as Binding, AttachmentBudget,
    AttachmentShapeCause as Shape, ClaimAttachment, ClaimIdentity, DecisionIdentity,
    EvidenceAttachmentCause as Cause, EvidenceAttachmentError as Fault, EvidenceAttachmentRefusal,
    EvidenceAttachmentResult, EvidenceIdentity, Locus, RawSourceRef, RecordingAttachment,
    UnresolvedReason,
};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Kind {
    Source,
    Package,
    Model,
    Clause,
    Claim,
    Assumption,
    Subject,
    Implementation,
    Method,
    Run,
    Artifact,
    Evidence,
    Decision,
}
impl Kind {
    fn read(kind: &str) -> Option<Self> {
        Some(match kind {
            "source-document" => Self::Source,
            "package" => Self::Package,
            "model-binding" => Self::Model,
            "clause" => Self::Clause,
            "claim" => Self::Claim,
            "assumption" => Self::Assumption,
            "semantic-subject" => Self::Subject,
            "implementation" => Self::Implementation,
            "method-provider" => Self::Method,
            "run" => Self::Run,
            "artifact" => Self::Artifact,
            "evidence" => Self::Evidence,
            "decision" => Self::Decision,
            _ => return None,
        })
    }

    fn original_name<'a>(self, original: &'a RecordingAttachment<'_>) -> Option<&'a str> {
        Some(match self {
            Self::Source => original.source(),
            Self::Package => original.package(),
            Self::Subject => original.subject(),
            Self::Method => original.method_provider(),
            Self::Run => original.run(),
            Self::Artifact => original.artifact(),
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug)]
struct Identity<'a> {
    kind: Kind,
    name: &'a str,
}

#[derive(Clone, Copy)]
enum Relation {
    Derived,
    Evaluates,
    Implements,
    Generated,
    Replays,
    Supports,
    Contradicts,
    Decides,
}

impl Relation {
    fn read(name: &str) -> Option<Self> {
        Some(match name {
            "derived-from" => Self::Derived,
            "evaluates" => Self::Evaluates,
            "implements" => Self::Implements,
            "generated-by" => Self::Generated,
            "replays" => Self::Replays,
            "supports" => Self::Supports,
            "contradicts" => Self::Contradicts,
            "decides" => Self::Decides,
            _ => return None,
        })
    }

    fn accepts_source(self, from: Kind) -> bool {
        use Kind::*;
        match self {
            Self::Derived => matches!(from, Claim | Evidence | Package),
            Self::Evaluates | Self::Replays => from == Run,
            Self::Implements => from == Implementation,
            Self::Generated => matches!(from, Run | Artifact | Evidence),
            Self::Supports | Self::Contradicts => from == Evidence,
            Self::Decides => from == Decision,
        }
    }

    fn accepts_target(self, from: Kind, to: Kind) -> bool {
        use Kind::*;
        match self {
            Self::Derived => matches!(
                to,
                Assumption | Claim | Clause | Source | Artifact | Evidence
            ),
            Self::Evaluates => to == Subject,
            Self::Implements => matches!(to, Clause | Claim),
            Self::Generated if from == Run => to == Method,
            Self::Generated | Self::Replays => to == Run,
            Self::Supports | Self::Contradicts | Self::Decides => to == Claim,
        }
    }

    fn binds_original(self, from: Kind, to: Kind) -> bool {
        use Kind::*;
        matches!(
            (self, from, to),
            (Self::Derived, Package, Source)
                | (Self::Evaluates, Run, Subject)
                | (Self::Generated, Run, Method)
                | (Self::Generated, Artifact, Run)
        )
    }
}

struct EdgeDraft<'a> {
    from: Identity<'a>,
    to: Identity<'a>,
    relation: &'a str,
}
struct Edge {
    from: usize,
    to: usize,
    relation: Relation,
}

#[derive(Clone, Copy, Default)]
struct Path<'a> {
    indexed: Option<(&'static str, usize)>,
    fields: [Option<&'a str>; 2],
}

impl<'a> Path<'a> {
    fn member(group: &'static str, index: usize, field: &'a str) -> Self {
        Self {
            indexed: Some((group, index)),
            fields: [(!field.is_empty()).then_some(field), None],
        }
    }

    fn key(mut self, name: &'a str) -> Self {
        if self.fields[0].is_none() {
            self.fields[0] = Some(name);
        } else {
            self.fields[1] = Some(name);
        }
        self
    }

    fn locus(self, owner: &Provision<'_>) -> Result<Locus, Fault> {
        let mut digits = [0; usize::BITS as usize];
        let mut tokens = [None; 4];
        if let Some((group, index)) = self.indexed {
            owner.admit(ProvisionKind::Traversal, u128::from(usize::BITS))?;
            let mut cursor = std::io::Cursor::new(&mut digits[..]);
            std::io::Write::write_fmt(&mut cursor, format_args!("{index}"))
                .map_err(|_| owner.allocation())?;
            let length = usize::try_from(cursor.position()).map_err(|_| owner.allocation())?;
            tokens[0] = Some(group);
            tokens[1] =
                Some(std::str::from_utf8(&digits[..length]).map_err(|_| owner.allocation())?);
        }
        tokens[2..].copy_from_slice(&self.fields);
        Ok(owner.at(owner.pointer(tokens.into_iter().flatten())?))
    }
}

fn refused(owner: &Provision<'_>, cause: Cause, path: Path<'_>) -> Fault {
    match path.locus(owner) {
        Ok(locus) => EvidenceAttachmentRefusal {
            cause,
            locus: ArtifactMember(locus),
        }
        .into(),
        Err(stop) => stop,
    }
}
fn shape(owner: &Provision<'_>, cause: Shape, path: Path<'_>) -> Fault {
    match path.locus(owner) {
        Ok(locus) => Fault::Shape { cause, locus },
        Err(stop) => stop,
    }
}

fn fields<'a, const N: usize>(
    owner: &Provision<'_>,
    object: NodeRef<'a>,
    names: [&'static str; N],
    at: impl Fn() -> Path<'a>,
) -> Result<[NodeRef<'a>; N], Fault> {
    let Node::Object(members) = object.node() else {
        return Err(shape(owner, Shape::Object, at()));
    };
    let mut found = [None; N];
    for (name, value) in members {
        owner.admit(ProvisionKind::Traversal, name.len() as u128 + N as u128)?;
        let Some(index) = names.iter().position(|key| *key == name) else {
            return Err(shape(owner, Shape::UnknownMember, at().key(name)));
        };
        found[index] = Some(value);
    }
    let mut output = [object; N];
    for (index, value) in found.into_iter().enumerate() {
        output[index] =
            value.ok_or_else(|| shape(owner, Shape::MissingMember, at().key(names[index])))?;
    }
    Ok(output)
}

fn nonempty<'a>(
    owner: &Provision<'_>,
    node: NodeRef<'a>,
    at: impl FnOnce() -> Path<'a>,
) -> Result<&'a str, Fault> {
    match node.node() {
        Node::String("") => Err(shape(owner, Shape::EmptyString, at())),
        Node::String(text) => Ok(text),
        _ => Err(shape(owner, Shape::String, at())),
    }
}

fn read_identity<'a>(
    owner: &Provision<'_>,
    node: NodeRef<'a>,
    at: impl Fn() -> Path<'a>,
) -> Result<Identity<'a>, Fault> {
    let [kind, name] = fields(owner, node, ["kind", "name"], &at)?;
    let kind = nonempty(owner, kind, || at().key("kind"))?;
    let kind =
        Kind::read(kind).ok_or_else(|| shape(owner, Shape::UnknownKind, at().key("kind")))?;
    let name = nonempty(owner, name, || at().key("name"))?;
    Ok(Identity { kind, name })
}

fn read_graph<'a>(
    owner: &Provision<'_>,
    root: NodeRef<'a>,
) -> Result<(Vec<Identity<'a>>, Vec<EdgeDraft<'a>>), Fault> {
    let [edges, format, nodes] = fields(owner, root, ["edges", "format", "nodes"], Path::default)?;
    if nonempty(owner, format, || Path::default().key("format"))? != "evidence-attachment/1" {
        return Err(shape(
            owner,
            Shape::WrongFormat,
            Path::default().key("format"),
        ));
    }
    let Node::Array(edges) = edges.node() else {
        return Err(shape(owner, Shape::Array, Path::default().key("edges")));
    };
    let Node::Array(nodes) = nodes.node() else {
        return Err(shape(owner, Shape::Array, Path::default().key("nodes")));
    };
    let mut known = Vec::new();
    owner.reserve(&mut known, nodes.len())?;
    for (index, node) in nodes.enumerate() {
        owner.admit(ProvisionKind::Traversal, 1)?;
        known.push(read_identity(owner, node, || {
            Path::member("nodes", index, "")
        })?);
    }
    let mut drafts = Vec::new();
    owner.reserve(&mut drafts, edges.len())?;
    for (index, edge) in edges.enumerate() {
        owner.admit(ProvisionKind::Traversal, 1)?;
        let at = |field| Path::member("edges", index, field);
        let [from, provenance, relation, scope, to] = fields(
            owner,
            edge,
            ["from", "provenance", "relation", "scope", "to"],
            || at(""),
        )?;
        let from = read_identity(owner, from, || at("from"))?;
        let to = read_identity(owner, to, || at("to"))?;
        nonempty(owner, provenance, || at("provenance"))?;
        nonempty(owner, scope, || at("scope"))?;
        let Node::String(relation) = relation.node() else {
            return Err(shape(owner, Shape::String, at("relation")));
        };
        drafts.push(EdgeDraft { from, to, relation });
    }
    Ok((known, drafts))
}

fn position(
    owner: &Provision<'_>,
    nodes: &[Identity<'_>],
    ordered: &[usize],
    identity: Identity<'_>,
) -> Result<Result<usize, usize>, Fault> {
    let mut low = 0;
    let mut high = ordered.len();
    while low < high {
        owner.admit(ProvisionKind::Traversal, 1)?;
        let middle = low + (high - low) / 2;
        let node = nodes[ordered[middle]];
        let order = match node.kind.cmp(&identity.kind) {
            std::cmp::Ordering::Equal => owner.compare(node.name, identity.name)?,
            order => order,
        };
        match order {
            std::cmp::Ordering::Less => low = middle + 1,
            std::cmp::Ordering::Equal => return Ok(Ok(middle)),
            std::cmp::Ordering::Greater => high = middle,
        }
    }
    Ok(Err(low))
}

#[implements("FSpec-FR-310-AC-2", "FSpec-FR-310-AC-5", "FSpec-FR-310-AC-6")]
fn check_graph(
    owner: &Provision<'_>,
    nodes: &[Identity<'_>],
    drafts: &[EdgeDraft<'_>],
) -> Result<Vec<Edge>, Fault> {
    let mut ordered = Vec::new();
    let mut duplicate = None;
    owner.reserve(&mut ordered, nodes.len())?;
    for (index, node) in nodes.iter().copied().enumerate() {
        match position(owner, nodes, &ordered, node)? {
            Ok(_) => {
                duplicate.get_or_insert(index);
            }
            Err(at) => {
                owner.admit(ProvisionKind::Traversal, (ordered.len() - at) as u128 + 1)?;
                ordered.insert(at, index);
            }
        }
    }
    let mut edges = Vec::new();
    owner.reserve(&mut edges, drafts.len())?;
    // JCS orders edges before nodes, and from before relation before to.
    for (index, edge) in drafts.iter().enumerate() {
        let at = |field| Path::member("edges", index, field);
        let from = position(owner, nodes, &ordered, edge.from)?
            .map_err(|_| refused(owner, Cause::UnknownIdentity, at("from")))?;
        let relation = Relation::read(edge.relation)
            .ok_or_else(|| refused(owner, Cause::UnsupportedRelation, at("relation")))?;
        if !relation.accepts_source(edge.from.kind) {
            return Err(refused(owner, Cause::KindMismatch, at("from")));
        }
        let to = position(owner, nodes, &ordered, edge.to)?
            .map_err(|_| refused(owner, Cause::UnknownIdentity, at("to")))?;
        if !relation.accepts_target(edge.from.kind, edge.to.kind) {
            return Err(refused(owner, Cause::KindMismatch, at("to")));
        }
        edges.push(Edge {
            from: ordered[from],
            to: ordered[to],
            relation,
        });
    }
    if let Some(index) = duplicate {
        return Err(refused(
            owner,
            Cause::DuplicateIdentity,
            Path::member("nodes", index, ""),
        ));
    }
    Ok(edges)
}

#[implements("FR-621-AC-44")]
fn check_originals(
    owner: &Provision<'_>,
    originals: &[RecordingAttachment<'_>],
) -> Result<(), Fault> {
    for (second, original) in originals.iter().enumerate() {
        for (first, prior) in originals[..second].iter().enumerate() {
            if !owner.compare(original.run(), prior.run())?.is_eq() {
                continue;
            }
            for (left, right) in [
                (original.artifact(), prior.artifact()),
                (original.subject(), prior.subject()),
                (original.package(), prior.package()),
                (original.source(), prior.source()),
                (original.method_provider(), prior.method_provider()),
                (original.claim(), prior.claim()),
            ] {
                if !owner.compare(left, right)?.is_eq() {
                    return Err(Fault::ConflictingOriginals { first, second });
                }
            }
        }
    }
    Ok(())
}

fn matches_original(
    owner: &Provision<'_>,
    node: Identity<'_>,
    original: &RecordingAttachment<'_>,
) -> Result<bool, Fault> {
    match node.kind.original_name(original) {
        Some(name) => Ok(owner.compare(name, node.name)?.is_eq()),
        None => Ok(false),
    }
}

#[implements("FR-621-AC-46")]
fn check_custody(
    owner: &Provision<'_>,
    originals: &[RecordingAttachment<'_>],
    nodes: &[Identity<'_>],
    edges: &[Edge],
) -> Result<(), Fault> {
    let mut bound = Vec::new();
    owner.reserve(&mut bound, nodes.len())?;
    for node in nodes.iter().copied() {
        owner.admit(ProvisionKind::Traversal, 1)?;
        let protected = matches!(
            node.kind,
            Kind::Source
                | Kind::Package
                | Kind::Subject
                | Kind::Method
                | Kind::Run
                | Kind::Artifact
        );
        let mut admitted = !protected;
        for original in originals {
            if admitted || matches_original(owner, node, original)? {
                admitted = true;
                break;
            }
        }
        bound.push(admitted);
    }
    for (index, edge) in edges.iter().enumerate() {
        owner.admit(ProvisionKind::Traversal, 1)?;
        let from = nodes[edge.from];
        let to = nodes[edge.to];
        if !bound[edge.from] || !bound[edge.to] || !edge.relation.binds_original(from.kind, to.kind)
        {
            continue;
        }
        let mut allowed = false;
        for original in originals {
            if matches_original(owner, from, original)? && matches_original(owner, to, original)? {
                allowed = true;
                break;
            }
        }
        if !allowed {
            return Err(Fault::Unbound {
                cause: Binding::UnboundRelation,
                locus: Path::member("edges", index, "to").locus(owner)?,
            });
        }
    }
    if let Some(index) = bound.iter().position(|bound| !bound) {
        return Err(Fault::Unbound {
            cause: Binding::UnboundIdentity,
            locus: Path::member("nodes", index, "name").locus(owner)?,
        });
    }
    Ok(())
}

#[derive(Default)]
struct Links {
    derived_from: Vec<usize>,
    supporting: Vec<usize>,
    decision: Option<usize>,
    generated: bool,
}

fn insert_named(
    owner: &Provision<'_>,
    nodes: &[Identity<'_>],
    list: &mut Vec<usize>,
    id: usize,
) -> Result<(), Fault> {
    if let Err(at) = position(owner, nodes, list, nodes[id])? {
        owner.reserve(list, 1)?;
        owner.admit(ProvisionKind::Traversal, (list.len() - at) as u128 + 1)?;
        list.insert(at, id);
    }
    Ok(())
}

#[implements("FSpec-FR-310-AC-3", "FSpec-FR-310-AC-4")]
fn discharge(
    owner: &Provision<'_>,
    nodes: &[Identity<'_>],
    edges: &[Edge],
) -> Result<Vec<ClaimAttachment>, Fault> {
    let mut links = Vec::new();
    let mut claims = Vec::new();
    owner.reserve(&mut links, nodes.len())?;
    for (index, node) in nodes.iter().enumerate() {
        owner.admit(ProvisionKind::Traversal, 1)?;
        links.push(Links::default());
        if node.kind == Kind::Claim {
            insert_named(owner, nodes, &mut claims, index)?;
        }
    }
    for edge in edges {
        owner.admit(ProvisionKind::Traversal, 1)?;
        let target: &mut Links = &mut links[edge.to];
        match edge.relation {
            Relation::Derived => owner.push(&mut target.derived_from, edge.from)?,
            Relation::Supports => insert_named(owner, nodes, &mut target.supporting, edge.from)?,
            Relation::Decides => {
                let prefer = match target.decision {
                    Some(current) => owner
                        .compare(nodes[edge.from].name, nodes[current].name)?
                        .is_lt(),
                    None => true,
                };
                if prefer {
                    target.decision = Some(edge.from);
                }
            }
            Relation::Generated if nodes[edge.from].kind == Kind::Evidence => {
                links[edge.from].generated = true
            }
            _ => {}
        }
    }

    let mut results = Vec::new();
    owner.output_reserve(&mut results, claims.len())?;
    let mut visited = Vec::new();
    owner.reserve(&mut visited, nodes.len())?;
    owner.admit(ProvisionKind::Traversal, nodes.len() as u128)?;
    visited.resize(nodes.len(), false);
    let mut pending = Vec::new();
    for claim in claims {
        owner.admit(ProvisionKind::Traversal, nodes.len() as u128)?;
        visited.fill(false);
        visited[claim] = true;
        owner.push(&mut pending, claim)?;
        while let Some(node) = pending.pop() {
            owner.admit(ProvisionKind::Traversal, 1)?;
            for &child in &links[node].derived_from {
                owner.admit(ProvisionKind::Traversal, 1)?;
                if !visited[child] {
                    visited[child] = true;
                    owner.push(&mut pending, child)?;
                }
            }
        }
        let claim_name = ClaimIdentity(owner.output_name(nodes[claim].name)?);
        let mut has_support = false;
        let mut evidence = Vec::new();
        let linked = &links[claim];
        for &id in &linked.supporting {
            owner.admit(ProvisionKind::Traversal, 1)?;
            if links[id].generated && !visited[id] {
                has_support = true;
                if linked.decision.is_some() {
                    owner.output_reserve(&mut evidence, 1)?;
                    evidence.push(EvidenceIdentity(owner.output_name(nodes[id].name)?));
                }
            }
        }
        let result = match (has_support, linked.decision) {
            (true, Some(id)) => ClaimAttachment::Discharged {
                claim: claim_name,
                decision: DecisionIdentity(owner.output_name(nodes[id].name)?),
                evidence,
            },
            (true, None) => ClaimAttachment::Unresolved {
                claim: claim_name,
                reason: UnresolvedReason::NoDecision,
            },
            (false, _) => ClaimAttachment::Unresolved {
                claim: claim_name,
                reason: UnresolvedReason::NoIndependentEvidence,
            },
        };
        results.push(result);
    }
    Ok(results)
}

struct ResultWire<'a>(&'a [ClaimAttachment]);

fn identity<S: Sink + ?Sized>(
    writer: &mut Writer<'_, S>,
    kind: &str,
    name: &str,
) -> Result<(), Error> {
    writer.admit_work(filament_canonical::WorkKind::WriterVisit, name.len())?;
    writer.begin_object()?;
    writer.name("kind")?;
    writer.string(kind)?;
    writer.name("name")?;
    writer.string(name)?;
    writer.end_object()
}

impl Encode for ResultWire<'_> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.begin_object()?;
        writer.name("format")?;
        writer.string("evidence-attachment-result/1")?;
        writer.name("claims")?;
        writer.begin_array()?;
        for entry in self.0 {
            writer.begin_object()?;
            writer.name("claim")?;
            match entry {
                ClaimAttachment::Discharged {
                    claim,
                    decision,
                    evidence,
                } => {
                    identity(writer, "claim", claim.name())?;
                    writer.name("decision")?;
                    identity(writer, "decision", decision.name())?;
                    writer.name("evidence")?;
                    writer.begin_array()?;
                    for name in evidence {
                        identity(writer, "evidence", name.name())?;
                    }
                    writer.end_array()?;
                    writer.name("state")?;
                    writer.string("discharged")?;
                }
                ClaimAttachment::Unresolved { claim, reason } => {
                    identity(writer, "claim", claim.name())?;
                    writer.name("reason")?;
                    writer.string(match reason {
                        UnresolvedReason::NoIndependentEvidence => "no-independent-evidence",
                        UnresolvedReason::NoDecision => "no-decision",
                    })?;
                    writer.name("state")?;
                    writer.string("unresolved")?;
                }
            }
            writer.end_object()?;
        }
        writer.end_array()?;
        writer.end_object()
    }
}

pub(super) fn attach(
    bytes: &[u8],
    document: RawSourceRef,
    originals: &[RecordingAttachment<'_>],
    budget: AttachmentBudget<'_>,
) -> Result<EvidenceAttachmentResult, Fault> {
    let input_limit = budget.max_input_bytes;
    let owner = Provision::new(document, budget);
    owner.poll()?;
    check_originals(&owner, originals)?;
    if bytes.len() as u128 > u128::from(input_limit) {
        return Err(Fault::InputLimit {
            bound: input_limit,
            actual: bytes.len() as u128,
            locus: owner.root(),
        });
    }
    let tree = owner.read(bytes, input_limit)?;
    owner.check_canonical(bytes, &tree)?;
    let (nodes, drafts) = read_graph(&owner, tree.root())?;
    let edges = check_graph(&owner, &nodes, &drafts)?;
    check_custody(&owner, originals, &nodes, &edges)?;
    let claims = discharge(&owner, &nodes, &edges)?;
    let bytes = owner.encode(&ResultWire(&claims))?;
    Ok(EvidenceAttachmentResult { claims, bytes })
}
