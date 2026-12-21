// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-931-AC-11/12: canonical atom labels from checked expressions. Source
//! check nodes are normalized to this one arena before printing, so aliases
//! and source trivia cannot affect labels.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use filament_checked::node::{
    Arithmetic, CheckedLiteral, Connective, IntegerDivisionOperator, NodeKind, Visit,
};
use filament_checked::CheckedNode;
use filament_exact::IeeeWidth;
use filament_exact::{
    Bounds, CollectionKind, Integer, NodeKey, Stop, StorageBudget, Value, ValueType,
};
use filament_semantic_value::declaration::EqualityOperator;

/// A checked-expression shape the printer refuses as malformed.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum Malformation {
    /// An operand binder outside an IEEE ordering composition.
    #[error("a checker operand binder outside an IEEE ordering")]
    OperandBinderOutsideOrdering,
    /// An operand binder no operand reads.
    #[error("a checker operand binder no operand reads")]
    OperandBinderUnread,
    /// An IEEE ordering operand reading one binder twice.
    #[error("an IEEE ordering operand reading one binder twice")]
    BinderReadTwice,
}

/// Why a checked expression or reader projection has no canonical label.
///
/// Every variant but [`Self::Json`] and [`Self::Malformed`] names an
/// invariant of a checked expression that the printer found broken.
#[derive(Debug, thiserror::Error)]
pub enum CanonicalAtomError {
    /// A reader call lacks its admitted function.
    #[error("reader call has its admitted function")]
    ReaderCallFunction,
    /// The checked root is not retained.
    #[error("checked expression root is retained")]
    RootRetained,
    /// A reader projection node lacks its children.
    #[error("reader projection children are retained")]
    ReaderChildren,
    /// A reader projection node is not retained.
    #[error("reader projection node is retained")]
    ReaderNode,
    /// A reader projection node lacks its type.
    #[error("reader projection type is retained")]
    ReaderType,
    /// The reader projection root is not retained.
    #[error("reader projection root is retained")]
    ReaderRoot,
    /// The root was never rendered.
    #[error("checked expression root is rendered")]
    RootRendered,
    /// A node's operands are not retained.
    #[error("checked expression operands are retained")]
    OperandsRetained,
    /// A case arm does not name every payload binder.
    #[error("checked case arm names every payload binder")]
    CaseArmBinders,
    /// An operand is not rendered before its node.
    #[error("checked expression operands precede their node")]
    OperandsPrecede,
    /// A node is printed before it is planned.
    #[error("checked expression node is planned before it is printed")]
    NodePlanned,
    /// A binding site's operands are not planned.
    #[error("checked binding site operands are planned")]
    BindingSiteOperands,
    /// A local has no binding site.
    #[error("checked local has a binding site")]
    LocalBindingSite,
    /// A checker operand binder has no scope.
    #[error("checker operand binder has a scope")]
    OperandBinderScope,
    /// A case lacks its union's declared members.
    #[error("checked case has its union's declared members")]
    CaseUnionMembers,
    /// Case arms are not in declared member order.
    #[error("checked case arms are in declared member order")]
    CaseArmOrder,
    /// A case arm names no declared member.
    #[error("checked case arm names a declared member")]
    CaseArmMember,
    /// A union value has no canonical declaration identity.
    #[error("union value has a canonical declaration identity")]
    UnionDeclarationIdentity,
    /// A union value lacks its union's declared members.
    #[error("union value has its union's declared members")]
    UnionMembers,
    /// A union value names no declared member.
    #[error("union value names a declared member")]
    UnionMember,
    /// A call has no canonical declaration identity.
    #[error("checked call has a canonical declaration identity")]
    CallIdentity,
    /// An imported call has no canonical declaration identity.
    #[error("imported call has a canonical declaration identity")]
    ImportedCallIdentity,
    /// A record constructor has no canonical declaration identity.
    #[error("record constructor has a canonical declaration identity")]
    RecordIdentity,
    /// A record constructor has no declared field order.
    #[error("record constructor has checked declaration field order")]
    RecordFieldOrder,
    /// A record constructor's slots do not match its declaration.
    #[error("record constructor slots match its declaration")]
    RecordSlots,
    /// The form has no canonical printer.
    #[error("checked expression has no canonical printer for this form")]
    NoPrinter,
    /// A package declaration has no canonical text identity.
    #[error("package declaration has a canonical text identity")]
    PackageDeclarationIdentity,
    /// A literal has no canonical expression spelling.
    #[error("checked literal has no canonical expression spelling")]
    LiteralSpelling,
    /// An enum atom's declaration key is unavailable.
    #[error("enum atom declaration key is available")]
    EnumDeclarationKey,
    /// The expression is malformed.
    #[error("checked expression is malformed: {0}")]
    Malformed(#[source] Malformation),
    /// A text literal does not encode as JSON.
    #[error("{0}")]
    Json(serde_json::Error),
    /// The route's bounds or cancellation stopped the printer.
    #[error("the route stopped while printing a canonical atom")]
    Stopped(Stop),
}

impl From<Stop> for CanonicalAtomError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// One node of the arena: its kind with children remapped to arena indices,
/// borrowing the checked literal and type it was admitted with.
struct ExpressionNode<'a> {
    kind: NodeKind<usize, &'a CheckedLiteral>,
    value_type: &'a ValueType,
    /// The declaration key of the alias the source wrote as the type argument.
    type_argument: Option<String>,
}

#[derive(Default)]
/// Package-owned declaration rows used by the canonical checked-expression printer.
pub struct CanonicalRows {
    declarations: BTreeMap<NodeKey, String>,
    functions: BTreeMap<usize, String>,
    record_fields: BTreeMap<NodeKey, Vec<String>>,
    union_members: BTreeMap<NodeKey, Vec<String>>,
}

impl CanonicalRows {
    pub(crate) fn from_valuation(valuation: &crate::spine::clause::TemporalValuation) -> Self {
        Self {
            declarations: valuation.canonical_declarations.clone(),
            functions: valuation.canonical_functions.clone(),
            record_fields: valuation.canonical_record_fields.clone(),
            union_members: valuation.canonical_union_members.clone(),
        }
    }
    /// Build the declaration and function spellings a package-backed
    /// expression needs from its FR-940 read projection and the package's declared composites.
    ///
    /// # Errors
    ///
    /// A broken invariant of the projection, or [`CanonicalAtomError::Stopped`]
    /// when the route's bounds or cancellation stop the reading.
    pub fn from_projection(
        projection: &fsl_package::ReaderProtocolProjection,
        declared: &[fsl_package::DeclaredComposite],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, CanonicalAtomError> {
        let expression = CanonicalExpression::from_projection(projection, bounds, storage)?;
        let mut rows = Self::default();
        // The names the package's own declaration nodes list, for a declaration
        // no identity row selects.
        for composite in declared {
            bounds.poll()?;
            let key = composite.key.clone();
            if !rows.declarations.contains_key(&key) {
                rows.declarations
                    .insert(key.clone(), canonical_identity(&key)?);
            }
            match &composite.shape {
                fsl_package::DeclaredShape::Record(fields) => {
                    rows.record_fields
                        .entry(key)
                        .or_insert_with(|| fields.clone());
                }
                fsl_package::DeclaredShape::Union(members) => {
                    rows.union_members
                        .entry(key)
                        .or_insert_with(|| members.clone());
                }
                fsl_package::DeclaredShape::Tuple => {}
            }
        }
        for node in &expression.nodes {
            bounds.poll()?;
            match &node.kind {
                NodeKind::Call {
                    function: function_index,
                    ..
                } => {
                    let function = projection
                        .function(*function_index)
                        .ok_or(CanonicalAtomError::ReaderCallFunction)?;
                    rows.functions
                        .insert(*function_index, canonical_identity(function.node)?);
                }
                NodeKind::ImportedCall { callee, .. } => {
                    rows.declarations
                        .insert(callee.clone(), canonical_identity(callee)?);
                }
                NodeKind::Literal(CheckedLiteral(Value::Enum(member))) => {
                    let owner = member.variant().owner().clone();
                    rows.declarations
                        .insert(owner.clone(), canonical_identity(&owner)?);
                }
                NodeKind::Field { field, .. } => {
                    let declaration = field.declaration();
                    rows.declarations
                        .insert(declaration.clone(), canonical_identity(&declaration)?);
                }
                _ => {}
            }
        }
        Ok(rows)
    }
}

/// A checked expression arena with children remapped to its own indices.
pub(super) struct CanonicalExpression<'a> {
    nodes: Vec<ExpressionNode<'a>>,
    root: usize,
}

impl<'a> CanonicalExpression<'a> {
    /// Normalize a source condition from the checked tree, without reading
    /// the expression's source span.
    pub(super) fn from_source(
        root: CheckedNode<'a>,
        facts: &fsl_semantics::source::SourceFactsCell,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, CanonicalAtomError> {
        let mut pending = vec![(root, false)];
        let mut visited = HashSet::new();
        let mut postorder = Vec::new();
        while let Some((node, exiting)) = pending.pop() {
            bounds.poll()?;
            let id = node.id();
            if exiting {
                postorder.push(node);
                continue;
            }
            if !visited.insert(id) {
                continue;
            }
            pending.push((node, true));
            for child in node.children_iter().rev() {
                bounds.poll()?;
                pending.push((child, false));
            }
        }
        let indices = postorder
            .iter()
            .enumerate()
            .map(|(index, node)| {
                bounds.poll()?;
                Ok((node.id(), index))
            })
            .collect::<Result<HashMap<_, _>, Stop>>()?;
        let nodes = postorder
            .iter()
            .map(|node| {
                bounds.poll()?;
                let kind = node.kind().map_ref(
                    |child| indices.get(child).copied().unwrap_or(usize::MAX),
                    |literal| literal,
                    bounds,
                    storage,
                )?;
                Ok(ExpressionNode {
                    kind,
                    value_type: node.value_type(),
                    type_argument: facts.type_argument(*node).map(|alias| alias.node),
                })
            })
            .collect::<Result<Vec<_>, CanonicalAtomError>>()?;
        let root = *indices
            .get(&root.id())
            .ok_or(CanonicalAtomError::RootRetained)?;
        Ok(Self { nodes, root })
    }

    /// Normalize an FR-940 reader projection into the same arena used by the
    /// source route. Reader node indices and source `NodeId`s are independent
    /// of the printer, so both routes render the exact checked node forms
    /// through one implementation.
    pub(super) fn from_projection(
        projection: &'a fsl_package::ReaderProtocolProjection,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, CanonicalAtomError> {
        let root = projection.root();
        let mut pending = vec![(root, false)];
        let mut visited = HashSet::new();
        let mut postorder = Vec::new();
        while let Some((index, exiting)) = pending.pop() {
            bounds.poll()?;
            if exiting {
                postorder.push(index);
                continue;
            }
            if !visited.insert(index) {
                continue;
            }
            let children = projection
                .children(index)
                .ok_or(CanonicalAtomError::ReaderChildren)?;
            pending.push((index, true));
            for child in children.iter().rev() {
                bounds.poll()?;
                pending.push((*child, false));
            }
        }
        let indices = postorder
            .iter()
            .enumerate()
            .map(|(index, node)| {
                bounds.poll()?;
                Ok((*node, index))
            })
            .collect::<Result<HashMap<_, _>, Stop>>()?;
        let nodes = postorder
            .iter()
            .map(|index| {
                bounds.poll()?;
                let kind = projection
                    .kind(*index)
                    .ok_or(CanonicalAtomError::ReaderNode)?
                    .map_ref(
                        |child| indices.get(child).copied().unwrap_or(usize::MAX),
                        |literal| literal,
                        bounds,
                        storage,
                    )?;
                let value_type = projection
                    .value_type(*index)
                    .ok_or(CanonicalAtomError::ReaderType)?;
                Ok(ExpressionNode {
                    kind,
                    value_type,
                    type_argument: projection.type_argument(*index).map(str::to_owned),
                })
            })
            .collect::<Result<Vec<_>, CanonicalAtomError>>()?;
        let root = *indices
            .get(&projection.root())
            .ok_or(CanonicalAtomError::ReaderRoot)?;
        Ok(Self { nodes, root })
    }

    /// Render one checked condition using the FR-003 expression precedence
    /// rules and declaration keys held by the checked tree.
    ///
    /// Every binder prints under the declared name its checked binding site
    /// carries (FR-931 "Binders"), and a local read resolves through the
    /// binding sites that enclose it, innermost first. The same node under
    /// two scopes is rendered once per scope.
    pub(super) fn render(
        &self,
        binders: &[String],
        rows: &CanonicalRows,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<String, CanonicalAtomError> {
        let binders = binders
            .iter()
            .enumerate()
            .map(|(slot, name)| (slot, name.clone()))
            .collect::<Vec<_>>();
        self.render_with_slots(&binders, rows, bounds, storage)
    }

    /// Render with the reader projection's explicit local-slot mapping.
    /// Package projections retain local slots by their admitted binder rows,
    /// which need not be dense in the clause's declaration order.
    pub(super) fn render_with_slots(
        &self,
        binders: &[(usize, String)],
        rows: &CanonicalRows,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<String, CanonicalAtomError> {
        let mut scopes = Vec::<Scope>::new();
        let mut root_env: Env = None;
        for (slot, name) in binders {
            bounds.poll()?;
            scopes.push(Scope {
                parent: root_env,
                slot: *slot,
                entry: Entry::Name(name.clone()),
            });
            root_env = Some(scopes.len() - 1);
        }
        let mut printer = Printer {
            expression: self,
            rows,
            bounds,
            storage,
            scopes,
            memo: HashMap::new(),
            plans: HashMap::new(),
            reads: HashMap::new(),
        };
        let mut pending = vec![Step::Enter(self.root, root_env)];
        while let Some(step) = pending.pop() {
            self.bounds.poll()?;
            match step {
                Step::Enter(index, env) => {
                    let key = (index, env);
                    if printer.memo.contains_key(&key) || printer.plans.contains_key(&key) {
                        continue;
                    }
                    let plan = printer.plan(index, env)?;
                    pending.push(Step::Exit(index, env));
                    for (child, child_env) in plan.iter().rev() {
                        self.bounds.poll()?;
                        pending.push(Step::Enter(*child, *child_env));
                    }
                    printer.plans.insert(key, plan);
                }
                Step::Exit(index, env) => {
                    let key = (index, env);
                    if printer.memo.contains_key(&key) {
                        continue;
                    }
                    let printed = printer.print(index, env)?;
                    if let Some(reads) = printed.reads {
                        printer.reads.insert(key, reads);
                    }
                    printer.memo.insert(key, (printed.text, printed.precedence));
                }
            }
        }
        printer
            .memo
            .get(&(self.root, root_env))
            .map(|(text, _)| text.clone())
            .ok_or(CanonicalAtomError::RootRendered)
    }
}

impl CanonicalRows {
    fn aggregate_type_argument(
        &self,
        node: &ExpressionNode<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<String, Stop> {
        match &node.type_argument {
            Some(argument) => Ok(argument.clone()),
            None => self.type_argument(node.value_type, bounds, storage),
        }
    }

    fn type_argument(
        &self,
        value_type: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<String, Stop> {
        let mut spellings = fsl_semantics::model::spelling::SourceSpellings::default();
        for (key, declaration) in &self.declarations {
            spellings.name_node(key.clone(), declaration.clone());
        }
        fsl_semantics::model::spelling::resolved_fsl_spelling(
            value_type, &spellings, bounds, storage,
        )
    }
}

/// One scope: the binding site's slot and what a read of it prints as.
struct Scope {
    parent: Env,
    slot: usize,
    entry: Entry,
}

enum Entry {
    /// A binder printed under its declared name.
    Name(String),
    /// A checker-made IEEE ordering operand binder: a read of it prints the
    /// expression it holds (FR-931 "Binders").
    Operand { value: Key },
}

/// A checker IEEE ordering composition: its lesser and greater operands,
/// whether it is strict, and for each operand the three other reads of it.
type CompositionShape = (usize, usize, bool, [(usize, usize, usize, usize); 2]);

/// The innermost enclosing scope, `None` outside every binding site.
type Env = Option<usize>;
/// A node rendered under one scope.
type Key = (usize, Env);

enum Step {
    Enter(usize, Env),
    Exit(usize, Env),
}

/// FR-397 "Operand binders": the declared name of the checker's own binder.
const CHECKER_OPERAND: &str = "#ieee_operand";

/// A node's text, its precedence, and the checker binders it still needs a
/// `let` for.
struct Printed {
    text: String,
    precedence: u8,
    reads: Option<BTreeSet<usize>>,
}

struct Printer<'a> {
    expression: &'a CanonicalExpression<'a>,
    rows: &'a CanonicalRows,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    scopes: Vec<Scope>,
    memo: HashMap<Key, (String, u8)>,
    plans: HashMap<Key, Vec<Key>>,
    /// For a checker operand `let` chain or the comparison it wraps: the
    /// checker binders (scope indices) its reads still need a `let` for.
    reads: HashMap<Key, BTreeSet<usize>>,
}

impl Printer<'_> {
    fn bind(&mut self, env: Env, slot: usize, entry: Entry) -> Env {
        self.scopes.push(Scope {
            parent: env,
            slot,
            entry,
        });
        Some(self.scopes.len() - 1)
    }

    fn lookup(&self, env: Env, slot: usize) -> Option<usize> {
        let mut cursor = env;
        while let Some(index) = cursor {
            let scope = self.scopes.get(index)?;
            if scope.slot == slot {
                return Some(index);
            }
            cursor = scope.parent;
        }
        None
    }

    /// The nodes `index` renders from, each with the scope it is read under,
    /// in the order the binding sites' operands evaluate.
    #[ix_trace_rs::string_edge]
    fn plan(&mut self, index: usize, env: Env) -> Result<Vec<Key>, CanonicalAtomError> {
        let node = self
            .expression
            .nodes
            .get(index)
            .ok_or(CanonicalAtomError::OperandsRetained)?;
        // FR-931 "Binders": the checker's ordering composition prints as one
        // comparison, so only its two operands are rendered.
        if let Some((lesser, greater, _)) = self.composition(index, env)? {
            return Ok(vec![(lesser, env), (greater, env)]);
        }
        Ok(match &node.kind {
            NodeKind::Let {
                slot,
                name,
                value,
                body,
            } => {
                let entry = if name == CHECKER_OPERAND {
                    Entry::Operand {
                        value: (*value, env),
                    }
                } else {
                    Entry::Name(name.clone())
                };
                let inner = self.bind(env, *slot, entry);
                vec![(*value, env), (*body, inner)]
            }
            NodeKind::Query {
                slot,
                name,
                source,
                body,
                ..
            } => {
                let inner = self.bind(env, *slot, Entry::Name(name.clone()));
                vec![(*source, env), (*body, inner)]
            }
            NodeKind::Fold {
                accumulator,
                binder,
                accumulator_name,
                binder_name,
                source,
                step,
                identity,
            } => {
                let inner = self.bind(env, *accumulator, Entry::Name(accumulator_name.clone()));
                let inner = self.bind(inner, *binder, Entry::Name(binder_name.clone()));
                let mut plan = vec![(*source, env)];
                plan.extend(identity.map(|identity| (identity, env)));
                plan.push((*step, inner));
                plan
            }
            NodeKind::Seq {
                slot,
                name,
                low,
                high,
                body,
            } => {
                let inner = self.bind(env, *slot, Entry::Name(name.clone()));
                vec![(*low, env), (*high, env), (*body, inner)]
            }
            NodeKind::Case {
                scrutinee, arms, ..
            } => {
                let mut plan = vec![(*scrutinee, env)];
                for arm in arms {
                    self.bounds.poll()?;
                    if arm.names.len() != arm.binders.len() {
                        return Err(CanonicalAtomError::CaseArmBinders);
                    }
                    let mut inner = env;
                    for (slot, name) in arm.binders.iter().zip(&arm.names) {
                        self.bounds.poll()?;
                        inner = self.bind(inner, *slot, Entry::Name(name.clone()));
                    }
                    plan.push((arm.body, inner));
                }
                plan
            }
            kind => {
                let mut children = Vec::new();
                kind.map_ref(
                    |child| {
                        children.push(*child);
                    },
                    |_| (),
                    self.bounds,
                    self.storage,
                )?;
                children.into_iter().map(|child| (child, env)).collect()
            }
        })
    }

    fn text_of(&self, key: Key) -> Result<&(String, u8), CanonicalAtomError> {
        self.memo
            .get(&key)
            .ok_or(CanonicalAtomError::OperandsPrecede)
    }

    /// Text and precedence of a plain operand read under the node's scope.
    fn operand(&self, index: usize, env: Env) -> Result<(String, u8), CanonicalAtomError> {
        self.text_of((index, env)).cloned()
    }

    /// `C(l, g)` / `C=(l, g)` of FR-931 "Binders": the operands `l` and `g`
    /// and whether the composition is strict, when `index` is the checker's
    /// IEEE ordering composition over locals and literals.
    fn composition(
        &self,
        index: usize,
        env: Env,
    ) -> Result<Option<(usize, usize, bool)>, CanonicalAtomError> {
        let Some((lesser, greater, strict, operands)) = self.composition_shape(index) else {
            return Ok(None);
        };
        for (a, b, c, d) in operands {
            for other in [b, c, d] {
                if !self.same_operand(a, other, env)? {
                    return Ok(None);
                }
            }
        }
        Ok(Some((lesser, greater, strict)))
    }

    /// The node shape of a checker IEEE ordering composition at `index`: its
    /// lesser and greater operands, whether it is strict, and for each
    /// operand the three other reads [`Self::composition`] checks are it.
    fn composition_shape(&self, index: usize) -> Option<CompositionShape> {
        let nodes = &self.expression.nodes;
        let kind = |index: usize| nodes.get(index).map(|node| &node.kind);
        let NodeKind::Connective(Connective::And, _, ordinary, relation) = kind(index)? else {
            return None;
        };
        let NodeKind::Connective(Connective::And, _, left_ordinary, right_ordinary) =
            kind(*ordinary)?
        else {
            return None;
        };
        let NodeKind::IeeeNumericEquality(l0, l1) = kind(*left_ordinary)? else {
            return None;
        };
        let NodeKind::IeeeNumericEquality(g0, g1) = kind(*right_ordinary)? else {
            return None;
        };
        let (total, equal, strict) = match kind(*relation)? {
            NodeKind::Connective(Connective::And, _, total, apart) => {
                let NodeKind::Not(equal) = kind(*apart)? else {
                    return None;
                };
                (*total, *equal, true)
            }
            NodeKind::Connective(Connective::Or, _, total, equal) => (*total, *equal, false),
            _ => return None,
        };
        let NodeKind::IeeeTotalOrder(_, l2, g2) = kind(total)? else {
            return None;
        };
        let NodeKind::IeeeNumericEquality(l3, g3) = kind(equal)? else {
            return None;
        };
        let is_operand =
            |index: usize| matches!(kind(index), Some(NodeKind::Local(_) | NodeKind::Literal(_)));
        if !is_operand(*l0) || !is_operand(*g0) {
            return None;
        }
        let operands = [(*l0, *l1, *l2, *l3), (*g0, *g1, *g2, *g3)];
        Some((*l0, *g0, strict, operands))
    }

    /// Whether `a` and `b` are the same local read or the same literal.
    fn same_operand(&self, a: usize, b: usize, env: Env) -> Result<bool, Stop> {
        let nodes = &self.expression.nodes;
        Ok(
            match (nodes.get(a).map(|n| &n.kind), nodes.get(b).map(|n| &n.kind)) {
                (Some(NodeKind::Local(x)), Some(NodeKind::Local(y))) => {
                    self.lookup(env, *x) == self.lookup(env, *y)
                }
                (Some(NodeKind::Literal(x)), Some(NodeKind::Literal(y))) => {
                    x.equals(y, self.bounds, self.storage)?
                }
                _ => false,
            },
        )
    }

    /// The checker binder a local read reads, if it reads one.
    fn operand_binder(&self, index: usize, env: Env) -> Option<usize> {
        let NodeKind::Local(slot) = &self.expression.nodes.get(index)?.kind else {
            return None;
        };
        let scope = self.lookup(env, *slot)?;
        matches!(self.scopes[scope].entry, Entry::Operand { .. }).then_some(scope)
    }

    /// Whether the node at `index` is a population.
    fn is_population(&self, index: usize) -> bool {
        self.expression.nodes.get(index).is_some_and(|node| {
            matches!(
                &node.kind,
                NodeKind::AllInstances { .. }
                    | NodeKind::PopulationObjects { .. }
                    | NodeKind::NamedPopulation { .. }
            )
        })
    }

    /// Whether the node at `index` is the literal `true`, the checked form
    /// of a population `count` that writes no `where`.
    fn is_true(&self, index: usize) -> bool {
        self.expression.nodes.get(index).is_some_and(|node| {
            matches!(
                &node.kind,
                NodeKind::Literal(CheckedLiteral(Value::Boolean(true)))
            )
        })
    }

    /// The population and `where` condition texts of the filter at `index`,
    /// when it filters a population under the binder `slot` named `name` that
    /// the enclosing `only` or `sum` also binds, so the pair is one
    /// population form; any other filter source is a collection filter.
    fn population_filter(
        &self,
        index: usize,
        slot: usize,
        name: &str,
        env: Env,
    ) -> Option<(String, String)> {
        let NodeKind::Query {
            visit: Visit::Filter,
            slot: filter_slot,
            name: filter_name,
            source,
            ..
        } = &self.expression.nodes.get(index)?.kind
        else {
            return None;
        };
        if *filter_slot != slot || filter_name != name || !self.is_population(*source) {
            return None;
        }
        let plan = self.plans.get(&(index, env))?;
        let population = self.memo.get(plan.first()?)?.0.clone();
        let condition = self.memo.get(plan.get(1)?)?.0.clone();
        Some((population, condition))
    }

    /// The condition and summand texts of the guarded summand
    /// `if q then e else 0` planned under `key`, the form the checker gives
    /// an integer population sum's `where`.
    fn guarded_summand(&self, key: Key) -> Option<(String, String)> {
        let node = self.expression.nodes.get(key.0)?;
        if !matches!(node.value_type, ValueType::Integer | ValueType::Int(_)) {
            return None;
        }
        let NodeKind::If { otherwise, .. } = &node.kind else {
            return None;
        };
        let zero = matches!(
            &self.expression.nodes.get(*otherwise)?.kind,
            NodeKind::Literal(CheckedLiteral(Value::Integer(value))) if *value == Integer::zero()
        );
        let plan = self.plans.get(&key)?;
        let condition = self.memo.get(plan.first()?)?.0.clone();
        let summand = self.memo.get(plan.get(1)?)?.0.clone();
        zero.then_some((condition, summand))
    }

    #[ix_trace_rs::string_edge]
    fn print(&self, index: usize, env: Env) -> Result<Printed, CanonicalAtomError> {
        let rows = self.rows;
        let node = &self.expression.nodes[index];
        let plan = self
            .plans
            .get(&(index, env))
            .cloned()
            .ok_or(CanonicalAtomError::NodePlanned)?;
        let rendered = |child: usize| self.operand(child, env);
        let child = |child: usize| rendered(child).map(|(text, _)| text);
        let child_prec = |child: usize| rendered(child).map(|(_, precedence)| precedence);
        let planned = |position: usize| -> Result<(String, u8), CanonicalAtomError> {
            let key = plan
                .get(position)
                .copied()
                .ok_or(CanonicalAtomError::BindingSiteOperands)?;
            self.text_of(key).cloned()
        };
        let mut reads = None;
        let printed = match &node.kind {
            NodeKind::Literal(literal) => (
                literal_text(&literal.0, &rows.declarations, self.bounds, self.storage)?,
                10,
            ),
            NodeKind::Coerce(operand, _) => (child(*operand)?, child_prec(*operand)?),
            // A bounded integer widened to `Integer` is the same value, so the
            // conversion the checker inserts prints as its operand.
            NodeKind::ConvertScalar(target, operand)
                if matches!(
                    (target.target(), &self.expression.nodes[*operand].value_type),
                    (Some(ValueType::Integer), ValueType::Int(_))
                ) =>
            {
                (child(*operand)?, child_prec(*operand)?)
            }
            NodeKind::Local(slot) => {
                let scope = self
                    .lookup(env, *slot)
                    .ok_or(CanonicalAtomError::LocalBindingSite)?;
                match &self.scopes[scope].entry {
                    Entry::Name(name) => (name.clone(), 10),
                    Entry::Operand { value } => self.text_of(*value)?.clone(),
                }
            }
            NodeKind::Let { name, .. } => {
                let (value, _) = planned(0)?;
                let (body, body_precedence) = planned(1)?;
                if name == CHECKER_OPERAND {
                    // FR-931 "Binders": the checker's operand `let` is part of
                    // the comparison it wraps and prints as that comparison.
                    let inner = plan[1];
                    let own = inner.1.ok_or(CanonicalAtomError::OperandBinderScope)?;
                    let mut needed = self.reads.get(&inner).cloned().ok_or({
                        CanonicalAtomError::Malformed(Malformation::OperandBinderOutsideOrdering)
                    })?;
                    if !needed.remove(&own) {
                        return Err(CanonicalAtomError::Malformed(
                            Malformation::OperandBinderUnread,
                        ));
                    }
                    reads = Some(needed);
                    (body, body_precedence)
                } else {
                    (format!("let {name} = {value} in {body}"), 0)
                }
            }
            NodeKind::Case {
                declaration, arms, ..
            } => {
                let (scrutinee, _) = planned(0)?;
                let members = rows
                    .union_members
                    .get(declaration)
                    .ok_or(CanonicalAtomError::CaseUnionMembers)?;
                let mut printed_arms = String::new();
                if !arms.windows(2).all(|pair| pair[0].member < pair[1].member) {
                    return Err(CanonicalAtomError::CaseArmOrder);
                }
                for (position, arm) in arms.iter().enumerate() {
                    let member = members
                        .get(arm.member)
                        .ok_or(CanonicalAtomError::CaseArmMember)?;
                    let (body, _) = planned(position + 1)?;
                    let binders = if arm.names.is_empty() {
                        String::new()
                    } else {
                        format!("({})", arm.names.join(", "))
                    };
                    printed_arms.push_str(&format!("{member}{binders}: {body}; "));
                }
                (format!("case {scrutinee} {{ {printed_arms}}}"), 0)
            }
            NodeKind::UnionValue {
                declaration,
                member,
                arguments,
            } => {
                let identity = rows
                    .declarations
                    .get(declaration)
                    .ok_or(CanonicalAtomError::UnionDeclarationIdentity)?;
                let members = rows
                    .union_members
                    .get(declaration)
                    .ok_or(CanonicalAtomError::UnionMembers)?;
                let member = members
                    .get(*member)
                    .ok_or(CanonicalAtomError::UnionMember)?;
                let arguments = arguments
                    .iter()
                    .map(|argument| child(*argument))
                    .collect::<Result<Vec<_>, _>>()?;
                if arguments.is_empty() {
                    (format!("{identity}::{member}"), 10)
                } else {
                    (
                        format!("{identity}::{member}({})", arguments.join(", ")),
                        10,
                    )
                }
            }
            NodeKind::Query {
                visit,
                slot,
                name,
                source: source_index,
                body: body_index,
            } => {
                let keyword = match visit {
                    Visit::Map => "map",
                    Visit::Filter => "filter",
                    Visit::Forall => "forall",
                    Visit::Exists => "exists",
                    Visit::Count => "count",
                    Visit::Sum => "sum",
                    Visit::Only => "only",
                };
                let prefix = match visit {
                    Visit::Count | Visit::Sum | Visit::Only => {
                        format!(
                            "{keyword}<{}>",
                            rows.aggregate_type_argument(node, self.bounds, self.storage)?
                        )
                    }
                    _ => keyword.to_owned(),
                };
                let filtered = matches!(visit, Visit::Only | Visit::Sum)
                    .then(|| self.population_filter(*source_index, *slot, name, env))
                    .flatten();
                let guarded = (matches!(visit, Visit::Sum) && self.is_population(*source_index))
                    .then(|| plan.get(1).and_then(|key| self.guarded_summand(*key)))
                    .flatten();
                let text = if let Some((population, condition)) = filtered {
                    let (body, _) = planned(1)?;
                    format!("{prefix}({name} in {population} where {condition}: {body})")
                } else if let Some((condition, summand)) = guarded {
                    let (source, _) = planned(0)?;
                    format!("{prefix}({name} in {source} where {condition}: {summand})")
                } else if matches!(visit, Visit::Count) && self.is_population(*source_index) {
                    let (source, _) = planned(0)?;
                    let (condition, _) = planned(1)?;
                    if self.is_true(*body_index) {
                        format!("{prefix}({name} in {source})")
                    } else {
                        format!("{prefix}({name} in {source} where {condition})")
                    }
                } else {
                    let (source, _) = planned(0)?;
                    let (body, _) = planned(1)?;
                    format!("{prefix}({name} in {source}: {body})")
                };
                (text, 10)
            }
            NodeKind::Fold {
                accumulator_name,
                binder_name,
                identity,
                ..
            } => {
                let (source, _) = planned(0)?;
                let (step, _) = planned(if identity.is_some() { 2 } else { 1 })?;
                let type_argument =
                    rows.aggregate_type_argument(node, self.bounds, self.storage)?;
                match identity {
                    Some(_) => {
                        let (identity, _) = planned(1)?;
                        (
                            format!(
                                "fold<{type_argument}>({accumulator_name}, {binder_name} in {source}: {step}, identity: {identity})"
                            ),
                            10,
                        )
                    }
                    None => (
                        format!(
                            "reduce<{type_argument}>({accumulator_name}, {binder_name} in {source}: {step})"
                        ),
                        10,
                    ),
                }
            }
            NodeKind::Seq { name, .. } => {
                let (low, _) = planned(0)?;
                let (high, _) = planned(1)?;
                let (body, _) = planned(2)?;
                (format!("seq({name} in {low} .. {high}: {body})"), 10)
            }
            // Checked field and attribute names are already alias-free; no selected
            // row is needed to spell them. A `let`, `if`, `case` or operator base is
            // parenthesised before the postfix `.` (FR-931 "Parenthesisation").
            NodeKind::Attribute {
                reference, field, ..
            } => (
                format!(
                    "{}.{}",
                    postfix_base(child(*reference)?, child_prec(*reference)?),
                    field.name
                ),
                9,
            ),
            NodeKind::Field { operand, field, .. } => (
                format!(
                    "{}.{}",
                    postfix_base(child(*operand)?, child_prec(*operand)?),
                    field.name()
                ),
                9,
            ),
            NodeKind::If {
                condition,
                then,
                otherwise,
            } => (
                format!(
                    "if {} then {} else {}",
                    child(*condition)?,
                    child(*then)?,
                    child(*otherwise)?
                ),
                1,
            ),
            NodeKind::Contains(collection, value) => (
                format!("contains({}, {})", child(*collection)?, child(*value)?),
                10,
            ),
            NodeKind::Collection {
                collection_type,
                elements,
            } => {
                let constructor = match collection_type.kind() {
                    CollectionKind::Sequence => "sequence",
                    CollectionKind::Set => "set",
                    CollectionKind::Bag => "bag",
                    CollectionKind::OrderedSet => "ordered_set",
                };
                let elements = elements
                    .iter()
                    .map(|element| child(*element))
                    .collect::<Result<Vec<_>, _>>()?
                    .join(", ");
                (format!("{constructor}[{elements}]"), 10)
            }
            NodeKind::Call {
                function,
                arguments,
            } => {
                let function = rows
                    .functions
                    .get(function)
                    .ok_or(CanonicalAtomError::CallIdentity)?;
                let arguments = arguments
                    .iter()
                    .map(|argument| child(*argument))
                    .collect::<Result<Vec<_>, _>>()?
                    .join(", ");
                (format!("{function}({arguments})"), 10)
            }
            NodeKind::ImportedCall {
                callee, arguments, ..
            } => {
                let function = rows
                    .declarations
                    .get(callee)
                    .ok_or(CanonicalAtomError::ImportedCallIdentity)?;
                let arguments = arguments
                    .iter()
                    .map(|argument| child(*argument))
                    .collect::<Result<Vec<_>, _>>()?
                    .join(", ");
                (format!("{function}({arguments})"), 10)
            }
            NodeKind::Record { declaration, slots } => {
                let identity = rows
                    .declarations
                    .get(declaration)
                    .ok_or(CanonicalAtomError::RecordIdentity)?;
                let fields = rows
                    .record_fields
                    .get(declaration)
                    .ok_or(CanonicalAtomError::RecordFieldOrder)?;
                if fields.len() != slots.len() {
                    return Err(CanonicalAtomError::RecordSlots);
                }
                let members = fields
                    .iter()
                    .zip(slots)
                    .filter_map(|(field, slot)| match slot {
                        filament_checked::node::RecordSlot::Absent => None,
                        filament_checked::node::RecordSlot::Null => {
                            Some(Ok(format!("{field}: none")))
                        }
                        filament_checked::node::RecordSlot::Present(value) => {
                            Some(child(*value).map(|value| format!("{field}: {value}")))
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?
                    .join(", ");
                (format!("{identity} {{ {members} }}"), 10)
            }
            NodeKind::Order(operator, _, left, right) => binary(
                child(*left)?,
                child_prec(*left)?,
                ordering_text(*operator),
                child(*right)?,
                child_prec(*right)?,
                4,
                false,
            ),
            NodeKind::Equality(operator, _, left, right) => binary(
                child(*left)?,
                child_prec(*left)?,
                equality_text(*operator),
                child(*right)?,
                child_prec(*right)?,
                4,
                false,
            ),
            NodeKind::Arithmetic(operator, left, right) => {
                let (operator, precedence, right_associative) = match operator {
                    Arithmetic::Add => ("+", 6, false),
                    Arithmetic::Subtract => ("-", 6, false),
                    Arithmetic::Multiply => ("*", 7, false),
                };
                binary(
                    child(*left)?,
                    child_prec(*left)?,
                    operator,
                    child(*right)?,
                    child_prec(*right)?,
                    precedence,
                    right_associative,
                )
            }
            NodeKind::IntegerDivision {
                operator,
                left,
                right,
                ..
            } => binary(
                child(*left)?,
                child_prec(*left)?,
                match operator {
                    IntegerDivisionOperator::Div => "div",
                    IntegerDivisionOperator::Rem => "rem",
                    IntegerDivisionOperator::Mod => "mod",
                },
                child(*right)?,
                child_prec(*right)?,
                7,
                false,
            ),
            NodeKind::Connective(operator, _, left, right) => {
                if let Some((lesser, greater, strict)) = self.composition(index, env)? {
                    return self.print_composition(env, lesser, greater, strict);
                }
                let (operator, precedence, right_associative) = match operator {
                    Connective::And => ("and", 3, false),
                    Connective::Or => ("or", 2, false),
                    Connective::Implies => ("implies", 1, true),
                };
                binary(
                    child(*left)?,
                    child_prec(*left)?,
                    operator,
                    child(*right)?,
                    child_prec(*right)?,
                    precedence,
                    right_associative,
                )
            }
            NodeKind::Not(operand) => unary("not ", child(*operand)?, child_prec(*operand)?, 8),
            NodeKind::Negate(operand) => unary("-", child(*operand)?, child_prec(*operand)?, 8),
            NodeKind::Size(operand) => (format!("size({})", child(*operand)?), 10),
            NodeKind::PopulationObjects { population } => (declaration_text(population), 10),
            NodeKind::NamedPopulation { population, .. } => (declaration_text(population), 10),
            NodeKind::AllInstances { population } => {
                let population = child(*population)?;
                let type_argument = match &node.value_type {
                    ValueType::Collection(collection) => match collection.element() {
                        ValueType::Reference(identity) => identity
                            .owner_chain()
                            .last()
                            .map(|key| declaration_uri(key.package(), key.node())),
                        _ => None,
                    },
                    _ => None,
                };
                let prefix = type_argument
                    .map(|argument| format!("allInstances<{argument}>"))
                    .unwrap_or_else(|| "allInstances".to_owned());
                (format!("{prefix}({population})"), 10)
            }
            _ => {
                return Err(CanonicalAtomError::NoPrinter);
            }
        };
        Ok(Printed {
            text: printed.0,
            precedence: printed.1,
            reads,
        })
    }

    /// FR-931 "Binders": the checker's IEEE ordering composition prints as
    /// the one comparison it denotes. With no operand binder or one, the
    /// lesser operand is on the left; with two, the source orientation holds.
    fn print_composition(
        &self,
        env: Env,
        lesser: usize,
        greater: usize,
        strict: bool,
    ) -> Result<Printed, CanonicalAtomError> {
        let lesser_binder = self.operand_binder(lesser, env);
        let greater_binder = self.operand_binder(greater, env);
        let (left, left_precedence) = self.operand(lesser, env)?;
        let (right, right_precedence) = self.operand(greater, env)?;
        let needed = lesser_binder
            .into_iter()
            .chain(greater_binder)
            .collect::<BTreeSet<_>>();
        if needed.len()
            != usize::from(lesser_binder.is_some()) + usize::from(greater_binder.is_some())
        {
            return Err(CanonicalAtomError::Malformed(Malformation::BinderReadTwice));
        }
        // The outer `let` (the source's left operand) is the earlier scope.
        let greater_is_source_left = matches!(
            (lesser_binder, greater_binder),
            (Some(l), Some(g)) if g < l
        );
        let (operator, text) = if greater_is_source_left {
            (
                if strict { ">" } else { ">=" },
                (right, right_precedence, left, left_precedence),
            )
        } else {
            (
                if strict { "<" } else { "<=" },
                (left, left_precedence, right, right_precedence),
            )
        };
        let (text, precedence) = binary(text.0, text.1, operator, text.2, text.3, 4, false);
        Ok(Printed {
            text,
            precedence,
            reads: Some(needed),
        })
    }
}

/// `base` as the operand of a postfix `.`: grouped unless it binds at least as
/// tightly as a postfix form.
fn postfix_base(base: String, precedence: u8) -> String {
    if precedence < 9 {
        format!("({base})")
    } else {
        base
    }
}

fn canonical_identity(key: &NodeKey) -> Result<String, CanonicalAtomError> {
    let path = key
        .view()
        .path()
        .map(|segment| match segment {
            filament_exact::PathSegmentView::Text(text) => Some(text.to_owned()),
            filament_exact::PathSegmentView::Node(_) => None,
        })
        .collect::<Option<Vec<_>>>()
        .filter(|path| !path.is_empty())
        .ok_or(CanonicalAtomError::PackageDeclarationIdentity)?;
    Ok(format!("ix://{}/{}", key.package(), path.join("/")))
}

pub(crate) fn unit_identity(key: &NodeKey) -> Result<String, CanonicalAtomError> {
    let view = key.view();
    let mut path = view.path();
    // NodeOwner::nominal_key places a model unit's actual declaration
    // identity in its third segment at ordinal 0. Source and definition
    // units use their declaration path at UNIT_ORDINAL (2).
    if view.ordinal() == 0 {
        if let (
            Some(filament_exact::PathSegmentView::Text("scalar_type")),
            Some(filament_exact::PathSegmentView::Text("unit")),
            Some(filament_exact::PathSegmentView::Text(identity)),
            None,
        ) = (path.next(), path.next(), path.next(), path.next())
        {
            return Ok(identity.to_owned());
        }
    }
    canonical_identity(key)
}

/// Build labels solely from the retained checked source conditions and their
/// positional clause binders. Source slices are deliberately not involved.
///
/// # Errors
///
/// A broken invariant of a checked condition, or
/// [`CanonicalAtomError::Stopped`] when the route's bounds or cancellation
/// stop the printer.
pub fn source_labels(
    valuation: &crate::spine::clause::TemporalValuation,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<BTreeMap<filament_checked::model::temporal::FormulaNodeId, String>, CanonicalAtomError>
{
    let clause = &valuation.clause;
    let mut binders = vec![clause.over().0.clone()];
    if let Some((trigger, _)) = clause.trigger() {
        binders.push(trigger.to_owned());
    }
    binders.extend(clause.captures().iter().map(|(name, _)| name.to_owned()));
    let rows = CanonicalRows::from_valuation(valuation);
    valuation
        .checked_conditions
        .iter()
        .map(|(atom, body)| {
            CanonicalExpression::from_source(body.root(), &valuation.source_facts, bounds, storage)
                .and_then(|expression| expression.render(&binders, &rows, bounds, storage))
                .map(|label| (*atom, format!("holds({label})")))
        })
        .collect()
}

/// Build the canonical atom text from an FR-940 package clause-term view.
/// Binder names and slot identities come only from the admitted package
/// projection and clause form; the caller supplies the package-derived type
/// rows used by the shared printer.
///
/// # Errors
///
/// As [`source_labels`].
pub fn package_label(
    term: &fsl_package::BareClauseTerm,
    rows: &CanonicalRows,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<String, CanonicalAtomError> {
    let slots = term
        .named_binders()
        .map(|(slot, name)| (slot, name.to_owned()))
        .collect::<Vec<_>>();
    CanonicalExpression::from_projection(term.projection(), bounds, storage)?
        .render_with_slots(&slots, rows, bounds, storage)
        .map(|label| format!("holds({label})"))
}

fn binary(
    left: String,
    left_precedence: u8,
    operator: &str,
    right: String,
    right_precedence: u8,
    precedence: u8,
    right_associative: bool,
) -> (String, u8) {
    let left =
        if left_precedence < precedence || (right_associative && left_precedence == precedence) {
            format!("({left})")
        } else {
            left
        };
    let right = if right_precedence < precedence
        || (!right_associative && right_precedence == precedence)
    {
        format!("({right})")
    } else {
        right
    };
    (format!("{left} {operator} {right}"), precedence)
}

fn unary(operator: &str, operand: String, precedence: u8, own_precedence: u8) -> (String, u8) {
    if precedence < own_precedence {
        (
            format!("{} ({operand})", operator.trim_end()),
            own_precedence,
        )
    } else {
        (format!("{operator}{operand}"), own_precedence)
    }
}

fn ordering_text(operator: filament_exact::OrderingOperator) -> &'static str {
    use filament_exact::OrderingOperator as Operator;
    match operator {
        Operator::Less => "<",
        Operator::LessOrEqual => "<=",
        Operator::Greater => ">",
        Operator::GreaterOrEqual => ">=",
    }
}

fn equality_text(operator: EqualityOperator) -> &'static str {
    match operator {
        EqualityOperator::Equal => "=",
        EqualityOperator::NotEqual => "!=",
    }
}

fn declaration_text(declaration: &filament_checked::key::DeclarationKey) -> String {
    declaration_uri(&declaration.package, &declaration.node)
}

fn declaration_uri(package: &str, node: &str) -> String {
    format!("ix://{package}/{node}")
}

fn literal_text(
    value: &Value,
    declarations: &BTreeMap<NodeKey, String>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<String, CanonicalAtomError> {
    let decimal = |integer: &Integer| integer.to_decimal_text(bounds, storage);
    match value {
        Value::Boolean(value) => Ok(value.to_string()),
        Value::Float(value) => Ok(match value.width() {
            IeeeWidth::Binary32 => format!("float32(bits: 0x{:08x})", value.bits()),
            IeeeWidth::Binary64 => format!("float64(bits: 0x{:016x})", value.bits()),
        }),
        Value::Integer(value) => Ok(decimal(value)?.as_str().to_owned()),
        Value::Rational(value) => Ok(format!(
            "rational({}, {})",
            decimal(value.numerator())?,
            decimal(value.denominator())?
        )),
        Value::Quantity(value) => {
            let unit = value
                .unit()
                .declared_key()
                .ok_or(CanonicalAtomError::LiteralSpelling)?;
            Ok(format!(
                "rational({}, {}) {}",
                decimal(value.magnitude().numerator())?,
                decimal(value.magnitude().denominator())?,
                unit_identity(unit)?
            ))
        }
        Value::Decimal(value) => Ok(format!(
            "decimal({}, {})",
            decimal(value.representation().coefficient())?,
            value.representation().scale()
        )),
        Value::Text(value) => {
            serde_json::to_string(value.retained()).map_err(CanonicalAtomError::Json)
        }
        Value::String(value) => {
            serde_json::to_string::<str>(value).map_err(CanonicalAtomError::Json)
        }
        Value::Enum(member) => {
            let owner = member.variant().owner();
            let identity = declarations
                .get(owner)
                .cloned()
                .ok_or(CanonicalAtomError::EnumDeclarationKey)?;
            Ok(format!("{identity}::{}", member.variant().case()))
        }
        _ => Err(CanonicalAtomError::LiteralSpelling),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_checked::node::ConnectiveOrigin;
    use filament_exact::{IeeeValue, Integer, IntegerInterval, Quantity, UnitId};
    use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    static BOOLEAN_TYPE: ValueType = ValueType::Boolean;
    static INTEGER_TYPE: ValueType = ValueType::Integer;
    static TRUE_LITERAL: CheckedLiteral = CheckedLiteral(Value::Boolean(true));
    static FALSE_LITERAL: CheckedLiteral = CheckedLiteral(Value::Boolean(false));
    fn static_float_literal(bits: u64) -> &'static CheckedLiteral {
        use std::sync::OnceLock;
        static FLOATS: OnceLock<[CheckedLiteral; 2]> = OnceLock::new();
        let literals = FLOATS.get_or_init(|| [float_literal(A), float_literal(0)]);
        if bits == 0 { &literals[1] } else { &literals[0] }
    }

    fn ordinary<'a>(
        nodes: &mut Vec<ExpressionNode<'a>>,
        kind: NodeKind<usize, &'a CheckedLiteral>,
    ) -> usize {
        nodes.push(ExpressionNode {
            kind,
            value_type: &BOOLEAN_TYPE,
            type_argument: None,
        });
        nodes.len() - 1
    }

    fn typed<'a>(
        nodes: &mut Vec<ExpressionNode<'a>>,
        kind: NodeKind<usize, &'a CheckedLiteral>,
        value_type: &'a ValueType,
    ) -> usize {
        nodes.push(ExpressionNode {
            kind,
            value_type,
            type_argument: None,
        });
        nodes.len() - 1
    }

    fn float<'a>(nodes: &mut Vec<ExpressionNode<'a>>, literal: &'a CheckedLiteral) -> usize {
        ordinary(nodes, NodeKind::Literal(literal))
    }

    fn float_literal(bits: u64) -> CheckedLiteral {
        CheckedLiteral(Value::Float(IeeeValue::binary64(bits)))
    }

    fn interval(lower: i64, upper: i64) -> IntegerInterval {
        IntegerInterval::construct(
            Integer::from(lower),
            Integer::from(upper),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the fixture integer interval is admissible")
    }

    fn copy_type(value_type: &ValueType) -> ValueType {
        value_type
            .checked_copy(fixture_bounds(), fixture_storage())
            .expect("the fixture type copies within bounds")
    }

    fn admitted_unit(owner: serde_json::Value, qualified: &[&str]) -> UnitId {
        use fsl_semantics::value::{
            admit_unit_graph, DimensionPreimage, NodeOwner, OwnerSelection, UnitPreimage,
        };
        let dimension = DimensionPreimage::from_json(serde_json::json!({
            "version": "filament.dimension-node/v1",
            "owner": owner.clone(),
            "qualified_declaration": ["Fixture", "Length"],
            "terms": [],
        }), fixture_bounds(), fixture_storage())
        .expect("a fixture base dimension");
        let dimension_key = dimension
            .key(fixture_bounds(), fixture_storage())
            .expect("the dimension key admits");
        let unit = UnitPreimage::from_json(serde_json::json!({
            "version": "filament.unit-node/v1",
            "owner": owner.clone(),
            "qualified_declaration": qualified,
            "dimension_node_id": fsl_foundation::node_wire::node_key_to_json(
                &dimension_key,
                fixture_bounds(),
                fixture_storage(),
            )
                .expect("the dimension key serializes"),
            "target_unit_node_id": null,
            "scale": {"numerator": "1", "denominator": "1"},
            "offset": {"numerator": "0", "denominator": "1"},
        }), fixture_bounds(), fixture_storage())
        .expect("a fixture unit");
        let unit_key = unit
            .key(fixture_bounds(), fixture_storage())
            .expect("the unit key admits");
        let owner: NodeOwner = serde_json::from_value(owner).expect("a source owner");
        let selection = OwnerSelection::new([owner]);
        let graph = admit_unit_graph(
            [(dimension, dimension_key)],
            [(unit, unit_key.clone())],
            &selection,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the fixture unit graph admits");
        graph
            .declared_unit_id(unit_key)
            .expect("the admitted unit has an id")
    }

    /// FR-931 package projections retain their reader slot ids and map each
    /// id to the admitted temporal-clause binder before rendering.
    #[test]
    #[trace("TC-3039", "FR-931-AC-13")]
    fn reader_binder_slot_maps_to_the_clause_name() {
        let mut nodes = Vec::new();
        let root = ordinary(&mut nodes, NodeKind::Local(7));
        let expression = CanonicalExpression { nodes, root };
        assert_eq!(
            expression
                .render_with_slots(
                    &[(7, "clock".to_owned())],
                    &CanonicalRows::default(),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .unwrap(),
            "clock"
        );
    }

    /// The checker's FR-397 composition of `lesser < greater` (strict) or
    /// `lesser <= greater` over two operand nodes.
    fn composition(
        nodes: &mut Vec<ExpressionNode<'_>>,
        lesser: usize,
        greater: usize,
        strict: bool,
    ) -> usize {
        let and = |nodes: &mut Vec<ExpressionNode<'_>>, left, right| {
            ordinary(
                nodes,
                NodeKind::Connective(Connective::And, ConnectiveOrigin::Synthesized, left, right),
            )
        };
        let lesser_ordinary = ordinary(nodes, NodeKind::IeeeNumericEquality(lesser, lesser));
        let greater_ordinary = ordinary(nodes, NodeKind::IeeeNumericEquality(greater, greater));
        let both = and(nodes, lesser_ordinary, greater_ordinary);
        let total = ordinary(
            nodes,
            NodeKind::IeeeTotalOrder(filament_checked::node::OrderedKind::Float, lesser, greater),
        );
        let equal = ordinary(nodes, NodeKind::IeeeNumericEquality(lesser, greater));
        let relation = if strict {
            let apart = ordinary(nodes, NodeKind::Not(equal));
            and(nodes, total, apart)
        } else {
            ordinary(
                nodes,
                NodeKind::Connective(Connective::Or, ConnectiveOrigin::Synthesized, total, equal),
            )
        };
        and(nodes, both, relation)
    }

    fn operand_let(
        nodes: &mut Vec<ExpressionNode<'_>>,
        slot: usize,
        value: usize,
        body: usize,
    ) -> usize {
        ordinary(
            nodes,
            NodeKind::Let {
                slot,
                name: CHECKER_OPERAND.to_owned(),
                value,
                body,
            },
        )
    }

    fn render(nodes: Vec<ExpressionNode<'_>>, root: usize) -> Result<String, CanonicalAtomError> {
        CanonicalExpression { nodes, root }.render(
            &[],
            &CanonicalRows::default(),
            fixture_bounds(),
            fixture_storage(),
        )
    }

    #[test]
    #[trace("TC-3039", "FR-931-AC-11", "FR-931-AC-12")]
    fn quantity_literals_keep_exact_magnitudes_and_unit_declaration_identities() {
        for (package, numerator, denominator, expected) in [
            (
                "example/config-version",
                6_i64,
                4_i64,
                "rational(3, 2) ix://example/config-version/unit/ms",
            ),
            (
                "example/config-version",
                6,
                -4,
                "rational(-3, 2) ix://example/config-version/unit/ms",
            ),
            (
                "example/config-version",
                0,
                7,
                "rational(0, 1) ix://example/config-version/unit/ms",
            ),
            (
                "another/clock",
                3000,
                1,
                "rational(3000, 1) ix://another/clock/unit/ms",
            ),
        ] {
            let unit = admitted_unit(
                serde_json::json!({
                    "kind": "source",
                    "authority": "agent-ix",
                    "identity": package,
                    "package_name": package,
                }),
                &["unit", "ms"],
            );
            let quantity = Quantity::new(
                fixture_rational(numerator, denominator),
                unit.clone(),
            );
            let mut nodes = Vec::new();
            let literal = CheckedLiteral(Value::Quantity(quantity));
            let value_type = ValueType::Quantity(unit);
            let root = typed(
                &mut nodes,
                NodeKind::Literal(&literal),
                &value_type,
            );
            assert_eq!(render(nodes, root).unwrap(), expected);
        }
    }

    #[test]
    #[trace("TC-3039", "FR-931-AC-11", "FR-931-AC-12")]
    fn a_source_unit_path_is_not_a_model_unit_identity() {
        let unit = admitted_unit(
            serde_json::json!({
                "kind": "source",
                "authority": "agent-ix",
                "identity": "clock",
                "package_name": "clock",
            }),
            &["scalar_type", "unit", "ms"],
        );
        let value = Value::Quantity(Quantity::new(
            fixture_rational(3_i64, 1_i64),
            unit,
        ));
        assert_eq!(
            literal_text(
                &value,
                &BTreeMap::new(),
                fixture_bounds(),
                fixture_storage(),
            )
            .unwrap(),
            "rational(3, 1) ix://clock/scalar_type/unit/ms"
        );
    }

    const A: u64 = 0x3ff0_0000_0000_0000;
    const A_TEXT: &str = "float64(bits: 0x3ff0000000000000)";
    const Z_TEXT: &str = "float64(bits: 0x0000000000000000)";

    /// FR-931-AC-14: with one bound operand the composition prints
    /// lesser-left, the checker `let` and its name never print.
    #[test]
    #[trace("TC-3039", "FR-931-AC-14")]
    fn one_operand_binder_prints_the_lesser_operand_left() {
        let mut nodes = Vec::new();
        let a_value = float_literal(A);
        let zero_value = float_literal(0);
        let a = float(&mut nodes, &a_value);
        let negated = ordinary(&mut nodes, NodeKind::Negate(a));
        let zero = float(&mut nodes, &zero_value);
        let bound = ordinary(&mut nodes, NodeKind::Local(0));
        // `-A < Z`: the left operand is bound, the right is a literal.
        let body = composition(&mut nodes, bound, zero, true);
        let root = operand_let(&mut nodes, 0, negated, body);
        assert_eq!(
            render(nodes, root).unwrap(),
            format!("-{A_TEXT} < {Z_TEXT}")
        );

        // `Z >= -A` is the same tree, non-strict, with the operands read the other way.
        let mut nodes = Vec::new();
        let a_value = float_literal(A);
        let zero_value = float_literal(0);
        let a = float(&mut nodes, &a_value);
        let negated = ordinary(&mut nodes, NodeKind::Negate(a));
        let zero = float(&mut nodes, &zero_value);
        let bound = ordinary(&mut nodes, NodeKind::Local(0));
        let body = composition(&mut nodes, bound, zero, false);
        let root = operand_let(&mut nodes, 0, negated, body);
        assert_eq!(
            render(nodes, root).unwrap(),
            format!("-{A_TEXT} <= {Z_TEXT}")
        );
    }

    /// FR-931-AC-14: with two bound operands the source orientation holds,
    /// so `-A > -Z` and `-Z < -A` print as two different texts.
    #[test]
    #[trace("TC-3039", "FR-931-AC-14")]
    fn two_operand_binders_keep_the_source_orientation() {
        let two = |greater_first: bool| {
            let mut nodes = Vec::new();
            let a_value = float_literal(A);
            let zero_value = float_literal(0);
            let a = float(&mut nodes, &a_value);
            let left = ordinary(&mut nodes, NodeKind::Negate(a));
            let z = float(&mut nodes, &zero_value);
            let right = ordinary(&mut nodes, NodeKind::Negate(z));
            let outer = ordinary(&mut nodes, NodeKind::Local(0));
            let inner = ordinary(&mut nodes, NodeKind::Local(1));
            // `-A > -Z` composes (lesser, greater) = (inner, outer);
            // `-A < -Z` composes (outer, inner).
            let body = if greater_first {
                composition(&mut nodes, inner, outer, true)
            } else {
                composition(&mut nodes, outer, inner, true)
            };
            let inner_let = operand_let(&mut nodes, 1, right, body);
            let root = operand_let(&mut nodes, 0, left, inner_let);
            render(nodes, root).unwrap()
        };
        assert_eq!(two(true), format!("-{A_TEXT} > -{Z_TEXT}"));
        assert_eq!(two(false), format!("-{A_TEXT} < -{Z_TEXT}"));
    }

    /// FR-931-AC-14: a `#ieee_operand` let that wraps no composition, or
    /// whose binder nothing reads, is malformed and prints no text.
    #[test]
    #[trace("TC-3039", "FR-931-AC-14")]
    fn a_stray_checker_operand_let_is_malformed() {
        let mut nodes = Vec::new();
        let literal = float_literal(A);
        let value = float(&mut nodes, &literal);
        let truth = CheckedLiteral(Value::Boolean(true));
        let body = ordinary(
            &mut nodes,
            NodeKind::Literal(&truth),
        );
        let root = operand_let(&mut nodes, 0, value, body);
        assert!(matches!(
            render(nodes, root),
            Err(CanonicalAtomError::Malformed(
                Malformation::OperandBinderOutsideOrdering
            ))
        ));
    }

    /// FR-931 "Parenthesisation": a `case` or `let` under a field read is
    /// A two-member union `U` (`A`, `B`) with its declaration rows.
    fn union_rows() -> (NodeKey, CanonicalRows) {
        let key = NodeKey::construct(
            "p".to_owned(),
            vec![filament_exact::PathSegment::Text("U".into())],
            0,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the union key is admitted");
        let mut rows = CanonicalRows::default();
        rows.declarations.insert(key.clone(), "ix://p/U".to_owned());
        rows.union_members
            .insert(key.clone(), vec!["A".to_owned(), "B".to_owned()]);
        (key, rows)
    }

    /// A `case` over `U::B` whose arms name members `first` and `second`.
    fn case_over(
        nodes: &mut Vec<ExpressionNode>,
        key: &NodeKey,
        first: usize,
        second: usize,
    ) -> usize {
        let scrutinee = ordinary(
            nodes,
            NodeKind::UnionValue {
                declaration: key.clone(),
                member: 1,
                arguments: vec![],
            },
        );
        let truth = ordinary(
            nodes,
            NodeKind::Literal(&TRUE_LITERAL),
        );
        let arm = |member| filament_checked::node::CaseArm {
            member,
            binders: vec![],
            names: vec![],
            body: truth,
        };
        ordinary(
            nodes,
            NodeKind::Case {
                scrutinee,
                declaration: key.clone(),
                arms: vec![arm(first), arm(second)],
            },
        )
    }

    /// FR-931 "Parenthesisation": a `case`, `let` or `if` under a field read
    /// is parenthesised so the text parses back to the same tree.
    #[test]
    #[trace("TC-3039", "FR-931-AC-13")]
    fn a_case_or_let_under_a_field_read_is_parenthesised() {
        let (key, rows) = union_rows();
        let field_of = |build: &dyn Fn(&mut Vec<ExpressionNode>) -> usize| {
            let mut nodes = Vec::new();
            let operand = build(&mut nodes);
            let field = filament_checked::node::RecordField::new(key.clone(), "f");
            let root = ordinary(
                &mut nodes,
                NodeKind::Field {
                    operand,
                    field,
                    optional: false,
                },
            );
            CanonicalExpression { nodes, root }
                .render(&[], &rows, fixture_bounds(), fixture_storage())
                .unwrap()
        };
        assert_eq!(
            field_of(&|nodes| case_over(nodes, &key, 0, 1)),
            "(case ix://p/U::B { A: true; B: true; }).f"
        );
        assert_eq!(
            field_of(&|nodes| {
                let value = float(nodes, static_float_literal(A));
                let body = ordinary(nodes, NodeKind::Local(0));
                ordinary(
                    nodes,
                    NodeKind::Let {
                        slot: 0,
                        name: "v".to_owned(),
                        value,
                        body,
                    },
                )
            }),
            format!("(let v = {A_TEXT} in v).f")
        );
        assert_eq!(
            field_of(&|nodes| {
                let condition = ordinary(
                    nodes,
                    NodeKind::Literal(&TRUE_LITERAL),
                );
                let then = float(nodes, static_float_literal(A));
                let otherwise = float(nodes, static_float_literal(0));
                ordinary(
                    nodes,
                    NodeKind::If {
                        condition,
                        then,
                        otherwise,
                    },
                )
            }),
            format!("(if true then {A_TEXT} else {Z_TEXT}).f")
        );
    }

    /// FR-931-AC-13: arms out of declared member order are a typed fault,
    /// not a reordered print.
    #[test]
    #[trace("TC-3039", "FR-931-AC-13")]
    fn case_arms_out_of_declared_order_are_an_internal_fault() {
        let (key, rows) = union_rows();
        let mut nodes = Vec::new();
        let root = case_over(&mut nodes, &key, 1, 0);
        let fault = CanonicalExpression { nodes, root }
            .render(&[], &rows, fixture_bounds(), fixture_storage())
            .unwrap_err();
        assert!(matches!(fault, CanonicalAtomError::CaseArmOrder), "{fault}");
    }

    /// FR-931-AC-14: an author's `let ieee_operand_0 = e in ...` is an
    /// ordinary `let` printed with its declared name.
    #[test]
    #[trace("TC-3039", "FR-931-AC-14")]
    fn an_authors_let_prints_under_its_declared_name() {
        let mut nodes = Vec::new();
        let literal = float_literal(A);
        let value = float(&mut nodes, &literal);
        let read = ordinary(&mut nodes, NodeKind::Local(0));
        let root = ordinary(
            &mut nodes,
            NodeKind::Let {
                slot: 0,
                name: "ieee_operand_0".to_owned(),
                value,
                body: read,
            },
        );
        assert_eq!(
            render(nodes, root).unwrap(),
            format!("let ieee_operand_0 = {A_TEXT} in ieee_operand_0")
        );
    }

    /// FR-931-AC-16: query forms print the result type retained by the
    /// checked node, including a structural bounded integer.
    #[test]
    #[trace("TC-2601", "FR-931-AC-16")]
    fn count_sum_and_only_print_the_checked_result_type() {
        let bounded = ValueType::Int(
            interval(0, 4),
        );
        for (visit, integer_body, result_type, expected) in [
            (
                Visit::Count,
                false,
                copy_type(&bounded),
                "count<Int[0, 4]>(x in xs: true)",
            ),
            (
                Visit::Sum,
                true,
                ValueType::Integer,
                "sum<Integer>(x in xs: 0)",
            ),
            (
                Visit::Only,
                true,
                copy_type(&bounded),
                "only<Int[0, 4]>(x in xs: 0)",
            ),
        ] {
            let mut nodes = Vec::new();
            let source = ordinary(&mut nodes, NodeKind::Local(0));
            let zero_literal = CheckedLiteral(Value::Integer(Integer::zero()));
            let true_literal = CheckedLiteral(Value::Boolean(true));
            let body = if integer_body {
                typed(
                    &mut nodes,
                    NodeKind::Literal(&zero_literal),
                    &INTEGER_TYPE,
                )
            } else {
                typed(
                    &mut nodes,
                    NodeKind::Literal(&true_literal),
                    &BOOLEAN_TYPE,
                )
            };
            let root = typed(
                &mut nodes,
                NodeKind::Query {
                    visit,
                    slot: 1,
                    name: "x".to_owned(),
                    source,
                    body,
                },
                &result_type,
            );
            let expression = CanonicalExpression { nodes, root };
            assert_eq!(
                expression
                    .render(
                        &["xs".to_owned()],
                        &CanonicalRows::default(),
                        fixture_bounds(),
                        fixture_storage(),
                    )
                    .unwrap(),
                expected
            );
        }
    }

    /// FR-931-AC-16: a named scalar aggregate argument keeps its declaration
    /// identity while an otherwise identical structural type stays structural.
    #[test]
    #[trace("TC-2601", "FR-931-AC-16")]
    fn aggregate_type_alias_keeps_its_source_identity() {
        let bounded = ValueType::Int(
            interval(0, 4),
        );
        let mut nodes = Vec::new();
        let source = ordinary(&mut nodes, NodeKind::Local(0));
        let literal = CheckedLiteral(Value::Boolean(true));
        let body = typed(
            &mut nodes,
            NodeKind::Literal(&literal),
            &BOOLEAN_TYPE,
        );
        let root = typed(
            &mut nodes,
            NodeKind::Query {
                visit: Visit::Count,
                slot: 1,
                name: "x".to_owned(),
                source,
                body,
            },
            &bounded,
        );
        nodes[root].type_argument = Some("ix://I/Small".to_owned());
        let expression = CanonicalExpression { nodes, root };
        let rows = CanonicalRows::default();
        assert_eq!(
            expression
                .render(&["xs".to_owned()], &rows, fixture_bounds(), fixture_storage())
                .unwrap(),
            "count<ix://I/Small>(x in xs: true)"
        );
    }

    /// FR-931-AC-16: fold and reduce take their printed type from the checked
    /// result node and distinguish themselves by the retained identity.
    #[test]
    #[trace("TC-2601", "FR-931-AC-16")]
    fn fold_and_reduce_print_the_checked_result_type() {
        for (identity, expected) in [
            (Some(0), "fold<Integer>(acc, x in xs: acc, identity: 0)"),
            (None, "reduce<Integer>(acc, x in xs: acc)"),
        ] {
            let mut nodes = Vec::new();
            let source = ordinary(&mut nodes, NodeKind::Local(0));
            let identity_literal = CheckedLiteral(Value::Integer(Integer::zero()));
            let identity_node = identity.map(|_| {
                typed(
                    &mut nodes,
                    NodeKind::Literal(&identity_literal),
                    &INTEGER_TYPE,
                )
            });
            let step = ordinary(&mut nodes, NodeKind::Local(1));
            let root = typed(
                &mut nodes,
                NodeKind::Fold {
                    accumulator: 1,
                    binder: 2,
                    accumulator_name: "acc".to_owned(),
                    binder_name: "x".to_owned(),
                    source,
                    step,
                    identity: identity_node,
                },
                &INTEGER_TYPE,
            );
            let expression = CanonicalExpression { nodes, root };
            assert_eq!(
                expression
                    .render(
                        &["xs".to_owned()],
                        &CanonicalRows::default(),
                        fixture_bounds(),
                        fixture_storage(),
                    )
                    .unwrap(),
                expected
            );
        }
    }

    /// FR-931-AC-17: population `where` clauses print in their source form;
    /// population counts omit the expression colon.
    #[test]
    #[trace("TC-2601", "FR-931-AC-17")]
    fn population_query_forms_print_where_without_a_filter_call() {
        let population = filament_checked::key::DeclarationKey {
            package: "p".to_owned(),
            node: "P".to_owned(),
        };
        let mut nodes = Vec::new();
        let population_node = ordinary(
            &mut nodes,
            NodeKind::NamedPopulation {
                population: population.clone(),
                members: Vec::new(),
            },
        );
        let condition_literal = CheckedLiteral(Value::Boolean(true));
        let condition = ordinary(
            &mut nodes,
            NodeKind::Literal(&condition_literal),
        );
        let filtered_population = ordinary(
            &mut nodes,
            NodeKind::Query {
                visit: Visit::Filter,
                slot: 1,
                name: "x".to_owned(),
                source: population_node,
                body: condition,
            },
        );
        let result_literal = CheckedLiteral(Value::Integer(Integer::zero()));
        let result = typed(
            &mut nodes,
            NodeKind::Literal(&result_literal),
            &INTEGER_TYPE,
        );
        let only = typed(
            &mut nodes,
            NodeKind::Query {
                visit: Visit::Only,
                slot: 1,
                name: "x".to_owned(),
                source: filtered_population,
                body: result,
            },
            &INTEGER_TYPE,
        );
        assert_eq!(
            CanonicalExpression {
                nodes,
                root: only,
            }
            .render(&[], &CanonicalRows::default(), fixture_bounds(), fixture_storage())
            .unwrap(),
            "only<Integer>(x in ix://p/P where true: 0)"
        );

        let mut count_nodes = Vec::new();
        let count_population = ordinary(
            &mut count_nodes,
            NodeKind::NamedPopulation {
                population,
                members: Vec::new(),
            },
        );
        let count_condition_literal = CheckedLiteral(Value::Boolean(true));
        let count_condition = ordinary(
            &mut count_nodes,
            NodeKind::Literal(&count_condition_literal),
        );
        let count = typed(
            &mut count_nodes,
            NodeKind::Query {
                visit: Visit::Count,
                slot: 1,
                name: "x".to_owned(),
                source: count_population,
                body: count_condition,
            },
            &INTEGER_TYPE,
        );
        assert_eq!(
            CanonicalExpression {
                nodes: count_nodes,
                root: count,
            }
                .render(&[], &CanonicalRows::default(), fixture_bounds(), fixture_storage())
                .unwrap(),
            "count<Integer>(x in ix://p/P)"
        );
    }

    /// FR-931-AC-17: an integer population sum whose `where` the checker
    /// folded into an `if q then e else 0` summand prints its `where` form.
    #[test]
    #[trace("TC-2601", "FR-931-AC-17")]
    fn a_folded_population_sum_prints_its_where() {
        let population = filament_checked::key::DeclarationKey {
            package: "p".to_owned(),
            node: "P".to_owned(),
        };
        let mut nodes = Vec::new();
        let source = ordinary(
            &mut nodes,
            NodeKind::NamedPopulation {
                population,
                members: Vec::new(),
            },
        );
        let condition_literal = CheckedLiteral(Value::Boolean(true));
        let condition = ordinary(
            &mut nodes,
            NodeKind::Literal(&condition_literal),
        );
        let summand_literal = CheckedLiteral(Value::Integer(Integer::from(3u64)));
        let summand = typed(
            &mut nodes,
            NodeKind::Literal(&summand_literal),
            &INTEGER_TYPE,
        );
        let zero_literal = CheckedLiteral(Value::Integer(Integer::zero()));
        let zero = typed(
            &mut nodes,
            NodeKind::Literal(&zero_literal),
            &INTEGER_TYPE,
        );
        let guarded = typed(
            &mut nodes,
            NodeKind::If {
                condition,
                then: summand,
                otherwise: zero,
            },
            &INTEGER_TYPE,
        );
        let sum = typed(
            &mut nodes,
            NodeKind::Query {
                visit: Visit::Sum,
                slot: 1,
                name: "x".to_owned(),
                source,
                body: guarded,
            },
            &INTEGER_TYPE,
        );
        assert_eq!(
            CanonicalExpression { nodes, root: sum }
                .render(&[], &CanonicalRows::default(), fixture_bounds(), fixture_storage())
                .unwrap(),
            "sum<Integer>(x in ix://p/P where true: 3)"
        );
    }

    /// FR-931-AC-17: a population `count` writes its `where` only when its
    /// checked form holds one.
    #[test]
    #[trace("TC-2601", "FR-931-AC-17")]
    fn a_population_count_prints_where_only_with_a_condition() {
        let population = filament_checked::key::DeclarationKey {
            package: "p".to_owned(),
            node: "P".to_owned(),
        };
        let mut nodes = Vec::new();
        let source = ordinary(
            &mut nodes,
            NodeKind::NamedPopulation {
                population,
                members: Vec::new(),
            },
        );
        let condition_literal = CheckedLiteral(Value::Boolean(false));
        let condition = ordinary(
            &mut nodes,
            NodeKind::Literal(&condition_literal),
        );
        let count = typed(
            &mut nodes,
            NodeKind::Query {
                visit: Visit::Count,
                slot: 1,
                name: "x".to_owned(),
                source,
                body: condition,
            },
            &INTEGER_TYPE,
        );
        assert_eq!(
            CanonicalExpression { nodes, root: count }
                .render(&[], &CanonicalRows::default(), fixture_bounds(), fixture_storage())
                .unwrap(),
            "count<Integer>(x in ix://p/P where false)"
        );
    }

    /// FR-931-AC-17: a collection `filter` that is the source of a `count`
    /// keeps its own body, never read as a population `where`.
    #[test]
    #[trace("TC-2601", "FR-931-AC-17")]
    fn a_collection_filter_source_keeps_its_body() {
        let mut nodes = Vec::new();
        let collection = ordinary(&mut nodes, NodeKind::Local(0));
        let kept_literal = CheckedLiteral(Value::Boolean(true));
        let kept = ordinary(
            &mut nodes,
            NodeKind::Literal(&kept_literal),
        );
        let filtered = ordinary(
            &mut nodes,
            NodeKind::Query {
                visit: Visit::Filter,
                slot: 1,
                name: "y".to_owned(),
                source: collection,
                body: kept,
            },
        );
        let body_literal = CheckedLiteral(Value::Boolean(false));
        let body = ordinary(
            &mut nodes,
            NodeKind::Literal(&body_literal),
        );
        let count = typed(
            &mut nodes,
            NodeKind::Query {
                visit: Visit::Count,
                slot: 1,
                name: "x".to_owned(),
                source: filtered,
                body,
            },
            &INTEGER_TYPE,
        );
        assert_eq!(
            CanonicalExpression { nodes, root: count }
                .render(
                    &["xs".to_owned()],
                    &CanonicalRows::default(),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .unwrap(),
            "count<Integer>(x in filter(y in xs: true): false)"
        );
    }

    /// FR-931-AC-16: a type argument the source wrote as an alias declared by
    /// a dependency prints that alias's declaration key, never the structural
    /// spelling.
    #[test]
    #[trace("TC-2601", "FR-931-AC-16")]
    fn a_dependency_alias_prints_its_declaration_key() {
        let bounded = ValueType::Int(
            interval(0, 4),
        );
        let mut nodes = Vec::new();
        let source = ordinary(&mut nodes, NodeKind::Local(0));
        let body_literal = CheckedLiteral(Value::Boolean(true));
        let body = typed(
            &mut nodes,
            NodeKind::Literal(&body_literal),
            &BOOLEAN_TYPE,
        );
        let root = typed(
            &mut nodes,
            NodeKind::Query {
                visit: Visit::Count,
                slot: 1,
                name: "x".to_owned(),
                source,
                body,
            },
            &bounded,
        );
        nodes[root].type_argument = Some("ix://D/Lib/Small".to_owned());
        let rows = CanonicalRows::default();
        assert_eq!(
            CanonicalExpression { nodes, root }
                .render(&["xs".to_owned()], &rows, fixture_bounds(), fixture_storage())
                .unwrap(),
            "count<ix://D/Lib/Small>(x in xs: true)"
        );
    }
}
