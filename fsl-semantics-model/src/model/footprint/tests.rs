// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
#[cfg(test)]
mod funded_population_tests {
    use super::*;
    use filament_exact::{CancelCause, StorageClass};
    use fsl_semantics_value::test_context::context;
    use ix_trace_rs::trace;

    /// A native semantic-IR model with deliberately unsorted population rows.
    /// Its ordinary StateModel output is the independent ordering oracle.
    fn model() -> StateModel {
        let mut document: serde_json::Value = serde_json::from_str(include_str!(
            "../../../../examples/config-version/model.semantic-ir.json"
        ))
        .expect("real native semantic-IR fixture");
        let rows = document["populations"]
            .as_array_mut()
            .expect("native populations");
        let later = serde_json::from_str(
            &serde_json::to_string(&rows[0])
                .unwrap()
                .replace("config_history", "z_history"),
        )
        .unwrap();
        rows.insert(0, later);
        let bytes = serde_json::to_vec(&document).unwrap();
        let packages = crate::test_package_input([bytes.as_slice()]).unwrap();
        let (selection, document) = crate::model::intake::admit(
            "example/config-version",
            &packages,
            fsl_foundation::IntakeLimits::default(),
        )
        .unwrap();
        let (bounds, storage) = context();
        let package = crate::model::intake::read_domain_package(selection, &document, &bounds, &storage)
            .unwrap()
            .unwrap();
        let limits = crate::model::accounting::ModelNormalizationLimits::default();
        let crate::model::normalize::NormalizeOutcome::Completed(view) =
            crate::model::normalize::normalize(&package, limits, &bounds, &storage)
        else {
            panic!("real model fixture normalizes");
        };
        StateModel::from_views([view], TypeEnvironment::default(), limits)
    }

    fn assert_owner_rows(model: &StateModel, actual: &[PopulationTypes<'_>]) {
        let expected = model.populations();
        assert_eq!(actual.len(), expected.len());
        for (actual, expected) in actual.iter().zip(&expected) {
            assert_eq!(actual.key, &expected.key);
            assert_eq!(actual.members.len(), expected.member_types.len());
            for (actual, expected) in actual.members.iter().zip(&expected.member_types) {
                let owner = model
                    .type_identity_with_work(expected, &mut |_| Ok::<(), ()>(()))
                    .unwrap()
                    .unwrap();
                assert!(std::ptr::eq(*actual, owner));
            }
            let mut borrowed_original = false;
            model
                .try_for_each_population_with_work(&mut |_| Ok::<(), ()>(()), &mut |key, _, _| {
                    borrowed_original |= std::ptr::eq(actual.key, key);
                    Ok(())
                })
                .unwrap();
            assert!(
                borrowed_original,
                "reader keeps the original admitted declaration"
            );
        }
    }

    /// Under generous bounds the bounded population metadata is the
    /// unbounded derivation's, keeps the model's own identities in
    /// declaration-key order, and releases its storage with the admission.
    #[trace("FR-226-AC-13", "FR-155-AC-7")]
    #[test]
    fn population_metadata_under_bounds_matches_the_unbounded_derivation() {
        let model = model();
        let (bounds, storage) = context();
        let admission = FootprintAdmission::new(&bounds, &storage);
        let actual = populations_with_budget(&model, &admission).expect("generous bounds");
        assert!(storage.live() > 0, "the copied rows are reserved");
        drop(admission);
        assert_eq!(storage.live(), 0, "the admission releases its lease");
        assert_owner_rows(&model, &actual);
        assert!(actual[0].key.node.ends_with("/config_history"));
        assert!(actual[1].key.node.ends_with("/z_history"));
        let legacy = populations(&model).expect("the unbounded derivation");
        assert_eq!(actual.len(), legacy.len());
        for (actual, legacy) in actual.iter().zip(&legacy) {
            assert!(std::ptr::eq(actual.key, legacy.key));
            assert_eq!(actual.members, legacy.members);
        }
    }

    /// Cancellation stops the derivation with the cancellation stop itself,
    /// never a footprint refusal.
    #[trace("FR-226-AC-13", "FR-155-AC-7")]
    #[test]
    fn population_metadata_stops_on_cancellation() {
        let model = model();
        let (bounds, storage) = context();
        bounds.cancel().cancel(CancelCause::Requested);
        let result = populations_with_budget(&model, &FootprintAdmission::new(&bounds, &storage));
        assert!(matches!(
            result,
            Err(FootprintDerivationError::Stopped(Stop::Cancelled {
                cause: CancelCause::Requested
            }))
        ));
        assert_eq!(storage.live(), 0);
    }

    /// A storage owner too small for the copied rows stops the derivation
    /// with its workspace limit and holds no bytes afterwards.
    #[trace("FR-226-AC-13", "FR-155-AC-7")]
    #[test]
    fn population_metadata_stops_at_the_storage_bound() {
        let model = model();
        let (bounds, _) = context();
        let storage = StorageBudget::new(StorageClass::Builder, 8);
        let result = populations_with_budget(&model, &FootprintAdmission::new(&bounds, &storage));
        assert!(matches!(
            result,
            Err(FootprintDerivationError::Stopped(Stop::Physical(
                PhysicalStop::WorkspaceLimit {
                    class: StorageClass::Builder,
                    bound: 8,
                    ..
                }
            )))
        ));
        assert_eq!(storage.live(), 0);
    }

    /// Native expression-location equality is checked independently from its
    /// Ord implementation, including distinct but equal parent chains, and
    /// each step polls the caller's cancellation.
    #[trace("FR-226-AC-13", "FR-155-AC-5")]
    #[test]
    fn native_observation_location_lookup_polls_without_path_materialization() {
        use filament_semantic_value::location::ExpressionOwner;
        let owner = || ExpressionOwner::StateClause {
            clause: "step/post".repeat(8),
            index: 7,
        };
        let left = Location::at(owner(), &[4, 2, 9, 1]);
        let equal = Location::at(owner(), &[4, 2, 9, 1]);
        let unequal = Location::at(owner(), &[4, 2, 8, 1]);
        assert!(!left.shares_chain_with(&equal));
        let (bounds, _) = context();
        let mut poll = |_| bounds.poll();
        assert_eq!(location_equal_with_work(&left, &equal, &mut poll), Ok(true));
        assert_eq!(
            location_equal_with_work(&left, &unequal, &mut poll),
            Ok(false)
        );
        bounds.cancel().cancel(CancelCause::Deadline);
        assert_eq!(
            location_equal_with_work(&left, &equal, &mut |_| bounds.poll()),
            Err(Stop::Cancelled {
                cause: CancelCause::Deadline
            })
        );
    }
}
/// FR-356-AC-9, FR-356-AC-11, TC-902: the callee-body walks of the footprint
/// derivation keep the native stack constant. The old recursive bodies stay
/// here as the oracles.
#[cfg(test)]
mod stack_safe {
    use super::*;
    use crate::model::accounting::ModelNormalizationLimits;
    use crate::small_stack::on_small_stack;
    use ix_trace_rs::trace;

    type Kind = NodeKind<usize, ()>;

    /// A call-graph fixture: a flat arena of nodes and the root node of each
    /// function body, so building and dropping it never recurses.
    struct Arena {
        kinds: Vec<Kind>,
        value_type: ValueType,
        bodies: Vec<usize>,
        tables: Vec<Vec<usize>>,
    }

    impl Arena {
        fn new() -> Self {
            Self {
                kinds: Vec::new(),
                value_type: ValueType::Boolean,
                bodies: Vec::new(),
                tables: Vec::new(),
            }
        }

        fn push(&mut self, kind: Kind) -> usize {
            self.kinds.push(kind);
            self.kinds.len() - 1
        }

        fn call(&mut self, function: usize) -> usize {
            self.push(NodeKind::Call {
                function,
                arguments: Vec::new(),
            })
        }

        fn named_population(&mut self) -> usize {
            self.push(NodeKind::NamedPopulation {
                population: DeclarationKey {
                    package: "t".to_owned(),
                    node: "Pop".to_owned(),
                },
                members: Vec::new(),
            })
        }
    }

    #[derive(Clone, Copy)]
    struct Tree<'a> {
        arena: &'a Arena,
        at: usize,
    }

    impl<'a> ReadNode<'a> for Tree<'a> {
        type Child = usize;
        type Literal = ();
        type Children = std::vec::IntoIter<Self>;

        fn kind(self) -> &'a Kind {
            &self.arena.kinds[self.at]
        }

        fn at(self, child: usize) -> Self {
            Self {
                arena: self.arena,
                at: child,
            }
        }

        fn value_type(self) -> &'a ValueType {
            &self.arena.value_type
        }

        fn location(self) -> Option<&'a Location> {
            None
        }

        fn children(self) -> Self::Children {
            let children: Vec<usize> = match self.kind() {
                NodeKind::Value(child) | NodeKind::Not(child) => vec![*child],
                NodeKind::Connective(_, _, left, right) => vec![*left, *right],
                NodeKind::Call { arguments, .. } => arguments.clone(),
                NodeKind::AllInstances { population } => vec![*population],
                NodeKind::Dispatch {
                    receiver,
                    arguments,
                    ..
                } => std::iter::once(*receiver)
                    .chain(arguments.iter().copied())
                    .collect(),
                _ => Vec::new(),
            };
            children
                .into_iter()
                .map(|child| self.at(child))
                .collect::<Vec<_>>()
                .into_iter()
        }

        fn callee(self, _graph: Option<&'a dyn FootprintGraph>, function: usize) -> Option<Self> {
            self.arena.bodies.get(function).map(|root| self.at(*root))
        }

        fn dispatch_functions(self, _graph: Option<&'a dyn FootprintGraph>) -> Option<Vec<usize>> {
            match self.kind() {
                NodeKind::Dispatch { table, .. } => self.arena.tables.get(*table).cloned(),
                _ => None,
            }
        }
    }

    fn scope() -> BodyScope<'static> {
        BodyScope {
            name: "t",
            receivers: &[0],
            binds_result: false,
            parameters: Parameters::Borrowed(&[]),
            observed: Observed::None,
            observation: Observation::Current,
        }
    }

    fn with_reader<R>(run: impl FnOnce(&Reader<'_>) -> R) -> R {
        let types = TypeEnvironment::default();
        let model = StateModel::from_views(
            std::iter::empty(),
            TypeEnvironment::default(),
            ModelNormalizationLimits::default(),
        );
        let (bounds, storage) = fsl_semantics_value::test_context::context();
        let reader = Reader::new(&types, &model, &bounds, &storage)
            .expect("an empty model has no populations");
        run(&reader)
    }

    impl<'a> Reader<'a> {
        fn call_reads_recursive<N: ReadNode<'a>>(
            &self,
            call: N,
            index: usize,
            visiting: &mut BTreeSet<usize>,
        ) -> bool {
            if !visiting.insert(index) {
                return false;
            }
            let Some(body) = call.callee(self.graph, index) else {
                visiting.remove(&index);
                return false;
            };
            let safe =
                std::iter::once(body)
                    .chain(descendants(body))
                    .all(|node| match node.kind() {
                        NodeKind::Attribute { .. }
                        | NodeKind::Reaches { .. }
                        | NodeKind::AllInstances { .. }
                        | NodeKind::Lookup { .. }
                        | NodeKind::ReferenceLiteral { .. }
                        | NodeKind::Navigate { .. }
                        | NodeKind::ReachesEnd { .. }
                        | NodeKind::ProtocolReference { .. }
                        | NodeKind::ImportedCall { .. }
                        | NodeKind::Dispatch { .. } => false,
                        NodeKind::Call { function, .. } => {
                            self.call_reads_recursive(node, *function, visiting)
                        }
                        _ => true,
                    });
            visiting.remove(&index);
            safe
        }

        fn function_body_reads_recursive<N: ReadNode<'a>>(
            &self,
            scope: &BodyScope<'_>,
            call: N,
            index: usize,
            call_bindings: Vec<Holder>,
            visiting: &mut BTreeSet<(usize, Vec<Holder>)>,
            reads: &mut Vec<(SymbolicLocation, Observation)>,
        ) -> Result<(), FootprintDerivationError> {
            let unsupported = || FootprintRefusal::UnsupportedForm {
                clause: scope.name.to_owned(),
                form: "function call",
            };
            let Some(body) = call.callee(self.graph, index) else {
                return Err(unsupported().into());
            };
            self.walk_reads_recursive(scope, body, &call_bindings, visiting, reads)
        }

        fn walk_reads_recursive<N: ReadNode<'a>>(
            &self,
            scope: &BodyScope<'_>,
            root: N,
            bindings: &[Holder],
            visiting: &mut BTreeSet<(usize, Vec<Holder>)>,
            reads: &mut Vec<(SymbolicLocation, Observation)>,
        ) -> Result<(), FootprintDerivationError> {
            let mut pending = vec![root];
            while let Some(node) = pending.pop() {
                let observation = scope.observation_of(node.location());
                let unsupported = |form| FootprintRefusal::UnsupportedForm {
                    clause: scope.name.to_owned(),
                    form,
                };
                match node.kind() {
                    NodeKind::Attribute {
                        reference, field, ..
                    } => {
                        let field = self.field_key(field.owner.clone(), &field.name)?;
                        reads.push((
                            match self.holder_using(
                                scope,
                                node.at(*reference),
                                bindings,
                                &LegacyFootprint,
                            )? {
                                Holder::Receiver => SymbolicLocation::Field {
                                    object: FootprintObject::Receiver,
                                    field,
                                },
                                Holder::Parameter(name) => SymbolicLocation::Field {
                                    object: FootprintObject::Param(name),
                                    field,
                                },
                                Holder::Other => SymbolicLocation::AnyField { field },
                            },
                            observation,
                        ));
                    }
                    NodeKind::Reaches { edge, .. } => reads.push((
                        SymbolicLocation::AnyField {
                            field: self.field_key(edge.owner.clone(), &edge.name)?,
                        },
                        observation,
                    )),
                    NodeKind::ReferenceLiteral {
                        object_type,
                        identity,
                    } => {
                        if let Some(populations) = self.reference_literals.and_then(|literals| {
                            literals.get(&(object_type.clone(), identity.clone()))
                        }) {
                            reads.extend(populations.iter().map(|population| {
                                (
                                    SymbolicLocation::AnyMembership {
                                        population: population.clone(),
                                    },
                                    observation,
                                )
                            }));
                        }
                    }
                    NodeKind::Navigate { relationship, .. } => {
                        reads.push((
                            SymbolicLocation::AnyField {
                                field: relationship.clone(),
                            },
                            observation,
                        ));
                        let mut targets = Vec::new();
                        referenced_types(node.value_type(), &mut targets);
                        for target in targets {
                            reads.extend(self.populations_relating(&target)?.into_iter().map(
                                |population| {
                                    (
                                        SymbolicLocation::AnyMembership {
                                            population: population.clone(),
                                        },
                                        observation,
                                    )
                                },
                            ));
                        }
                    }
                    NodeKind::Call { function, .. } => {
                        if self.call_reads_recursive(node, *function, &mut BTreeSet::new()) {
                            pending.extend(node.children());
                            continue;
                        }
                        let NodeKind::Call { arguments, .. } = node.kind() else {
                            unreachable!()
                        };
                        let call_bindings = arguments
                            .iter()
                            .map(|argument| {
                                self.holder_using(
                                    scope,
                                    node.at(*argument),
                                    bindings,
                                    &LegacyFootprint,
                                )
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        pending.extend(arguments.iter().map(|argument| node.at(*argument)));
                        let key = (*function, call_bindings.clone());
                        if visiting.insert(key.clone()) {
                            let result = self.function_body_reads_recursive(
                                scope,
                                node,
                                *function,
                                call_bindings,
                                visiting,
                                reads,
                            );
                            visiting.remove(&key);
                            result?;
                        }
                    }
                    NodeKind::Dispatch {
                        receiver,
                        arguments,
                        ..
                    } => {
                        let mut actuals = Vec::with_capacity(arguments.len() + 1);
                        actuals.push(*receiver);
                        actuals.extend(arguments.iter().copied());
                        pending.extend(actuals.iter().map(|actual| node.at(*actual)));
                        let Some(functions) = node.dispatch_functions(self.graph) else {
                            return Err(unsupported("dispatched call").into());
                        };
                        for function in functions {
                            let call_bindings = actuals
                                .iter()
                                .map(|argument| {
                                    self.holder_using(
                                        scope,
                                        node.at(*argument),
                                        bindings,
                                        &LegacyFootprint,
                                    )
                                })
                                .collect::<Result<Vec<_>, _>>()?;
                            let key = (function, call_bindings.clone());
                            if visiting.insert(key.clone()) {
                                let result = self.function_body_reads_recursive(
                                    scope,
                                    node,
                                    function,
                                    call_bindings,
                                    visiting,
                                    reads,
                                );
                                visiting.remove(&key);
                                result?;
                            }
                        }
                    }
                    NodeKind::AllInstances { population } | NodeKind::Lookup { population, .. }
                        if let NodeKind::NamedPopulation { population, .. } =
                            node.at(*population).kind() =>
                    {
                        reads.push((
                            SymbolicLocation::AnyMembership {
                                population: population.clone(),
                            },
                            observation,
                        ));
                    }
                    NodeKind::AllInstances { .. } | NodeKind::Lookup { .. } => {
                        let mut targets = Vec::new();
                        referenced_types(node.value_type(), &mut targets);
                        for target in targets {
                            reads.extend(self.populations_relating(&target)?.into_iter().map(
                                |population| {
                                    (
                                        SymbolicLocation::AnyMembership {
                                            population: population.clone(),
                                        },
                                        observation,
                                    )
                                },
                            ));
                        }
                    }
                    NodeKind::Local(slot)
                        if bindings.is_empty() && scope.binds_result && *slot == 1 =>
                    {
                        let mut targets = Vec::new();
                        referenced_types(node.value_type(), &mut targets);
                        for target in targets {
                            reads.extend(self.populations_relating(&target)?.into_iter().map(
                                |population| {
                                    (
                                        SymbolicLocation::AnyMembership {
                                            population: population.clone(),
                                        },
                                        Observation::Post,
                                    )
                                },
                            ));
                        }
                    }
                    NodeKind::ImportedCall { .. } => {
                        return Err(unsupported("function call").into())
                    }
                    NodeKind::ReachesEnd { .. } => {
                        return Err(unsupported("relationship reachability").into())
                    }
                    NodeKind::ProtocolReference { .. } => {
                        return Err(unsupported("protocol reference").into())
                    }
                    _ => {}
                }
                pending.extend(node.children());
            }
            Ok(())
        }
    }

    /// One function body shape of the enumeration, calling `target`.
    fn body(arena: &mut Arena, shape: usize, target: usize) -> usize {
        match shape {
            0 => arena.push(NodeKind::Local(0)),
            1 => {
                let call = arena.call(target);
                arena.push(NodeKind::Value(call))
            }
            2 => {
                let named = arena.named_population();
                arena.push(NodeKind::AllInstances { population: named })
            }
            3 => {
                let argument = arena.push(NodeKind::Local(0));
                arena.push(NodeKind::Call {
                    function: target,
                    arguments: vec![argument],
                })
            }
            4 => {
                let call = arena.call(target);
                arena.push(NodeKind::AllInstances { population: call })
            }
            5 => arena.push(NodeKind::ProtocolReference { protocol: 0 }),
            6 => {
                let receiver = arena.push(NodeKind::Local(0));
                arena.tables.push(vec![target, (target + 1) % 3]);
                arena.push(NodeKind::Dispatch {
                    receiver,
                    table: arena.tables.len() - 1,
                    operation: 0,
                    arguments: Vec::new(),
                })
            }
            // A dispatch whose table names no functions: the refusal.
            8 => {
                let receiver = arena.push(NodeKind::Local(0));
                arena.push(NodeKind::Dispatch {
                    receiver,
                    table: usize::MAX,
                    operation: 0,
                    arguments: Vec::new(),
                })
            }
            _ => {
                let call = arena.call(target);
                let named = arena.named_population();
                let all = arena.push(NodeKind::AllInstances { population: named });
                arena.push(NodeKind::Connective(
                    filament_checked::node::Connective::And,
                    filament_checked::node::ConnectiveOrigin::Authored,
                    call,
                    all,
                ))
            }
        }
    }

    /// Every three-function call graph over the body shapes and targets (the
    /// fourth target names no function, and one shape dispatches through a
    /// table of none, so both refusals and the `visiting` release after the
    /// first are compared),
    /// with a root call of function 0, run through the new walks and the old
    /// recursive bodies: same result, same reads in the same order, same
    /// `visiting` afterwards, and the same answer of the call scan for each
    /// function.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_call_reads_matches_recursive() {
        const SHAPES: usize = 9;
        let options = SHAPES * 4;
        let mut checked = 0_usize;
        with_reader(|reader| {
            for code in 0..options.pow(3) {
                let mut arena = Arena::new();
                let mut rest = code;
                for _ in 0..3 {
                    let (shape, target) = ((rest % options) % SHAPES, (rest % options) / SHAPES);
                    rest /= options;
                    let root = body(&mut arena, shape, target);
                    arena.bodies.push(root);
                }
                let root = arena.call(0);
                let tree = Tree {
                    arena: &arena,
                    at: root,
                };
                for function in 0..3 {
                    assert_eq!(
                        reader.call_reads_no_model_state(tree, function, &mut BTreeSet::new()),
                        reader.call_reads_recursive(tree, function, &mut BTreeSet::new()),
                        "call scan of function {function}, graph {code}"
                    );
                }
                let (mut new_visiting, mut old_visiting) = (BTreeSet::new(), BTreeSet::new());
                let (mut new_reads, mut old_reads) = (Vec::new(), Vec::new());
                let new = reader.walk_reads(&scope(), tree, &[], &mut new_visiting, &mut new_reads);
                let old = reader.walk_reads_recursive(
                    &scope(),
                    tree,
                    &[],
                    &mut old_visiting,
                    &mut old_reads,
                );
                assert_eq!(new, old, "walk result, graph {code}");
                assert_eq!(new_reads, old_reads, "reads, graph {code}");
                assert_eq!(new_visiting, old_visiting, "visiting, graph {code}");
                checked += 1;
            }
        });
        assert_eq!(checked, options.pow(3));
    }

    const DEPTH: usize = 100_000;

    /// A chain of `DEPTH` function bodies, each calling the next, ending in
    /// `bottom`: the call scan descends the whole chain, and so does the read
    /// walk, whose bodies lead with a forbidden node so each level's scan
    /// stops at once (a scan of the whole remaining chain per level would be
    /// quadratic).
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_call_reads_deep() {
        on_small_stack(|| {
            with_reader(|reader| {
                // The call scan: `Value(Call next)` per level.
                for forbidden_bottom in [false, true] {
                    let mut arena = Arena::new();
                    for function in 0..DEPTH {
                        let call = arena.call(function + 1);
                        let root = arena.push(NodeKind::Value(call));
                        arena.bodies.push(root);
                    }
                    let bottom = if forbidden_bottom {
                        arena.push(NodeKind::ProtocolReference { protocol: 0 })
                    } else {
                        arena.push(NodeKind::Local(0))
                    };
                    arena.bodies.push(bottom);
                    let root = arena.call(0);
                    let tree = Tree {
                        arena: &arena,
                        at: root,
                    };
                    assert_eq!(
                        reader.call_reads_no_model_state(tree, 0, &mut BTreeSet::new()),
                        !forbidden_bottom
                    );
                }
                // The read walk: `AllInstances(Call next)` per level, a
                // named population read at the bottom.
                let mut arena = Arena::new();
                for function in 0..DEPTH {
                    let call = arena.call(function + 1);
                    let root = arena.push(NodeKind::AllInstances { population: call });
                    arena.bodies.push(root);
                }
                let named = arena.named_population();
                let bottom = arena.push(NodeKind::AllInstances { population: named });
                arena.bodies.push(bottom);
                let root = arena.call(0);
                let tree = Tree {
                    arena: &arena,
                    at: root,
                };
                let mut visiting = BTreeSet::new();
                let mut reads = Vec::new();
                reader
                    .walk_reads(&scope(), tree, &[], &mut visiting, &mut reads)
                    .expect("the chain reads");
                assert_eq!(reads.len(), 1, "the one read at the bottom of the chain");
                assert!(visiting.is_empty());
            });
        });
    }

    fn object(name: &str) -> EffectiveId {
        let (bounds, storage) = fsl_semantics_value::test_context::context();
        let original = filament_exact::OriginalDeclarationKey::construct(
            "p".to_owned(),
            name.to_owned(),
            &bounds,
            &storage,
        )
        .expect("a test declaration key");
        EffectiveId::construct(None, original, &bounds, &storage).expect("a test identity")
    }

    /// Bounds and a storage owner large enough for `DEPTH` nested type
    /// descriptors.
    fn deep_context() -> (filament_exact::Bounds, filament_exact::StorageBudget) {
        let (bounds, _) = fsl_semantics_value::test_context::context();
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, u64::MAX);
        (bounds, storage)
    }

    /// `wrapper` (0 option, 1 sequence, 2 map) around `inner`.
    fn wrap(
        wrapper: usize,
        inner: ValueType,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> ValueType {
        match wrapper {
            0 => ValueType::option(inner, bounds, storage),
            1 => ValueType::collection(
                filament_exact::CollectionType::new(
                    filament_exact::CollectionKind::Sequence,
                    inner,
                    None,
                ),
                bounds,
                storage,
            ),
            _ => ValueType::map(
                filament_exact::MapType::new(ValueType::String, inner, None).expect("a leaf key"),
                bounds,
                storage,
            ),
        }
        .expect("a test type descriptor")
    }

    /// The old recursive body of `referenced_types`.
    fn referenced_types_recursive(value_type: &ValueType, found: &mut Vec<EffectiveId>) {
        match value_type {
            ValueType::Reference(target) => found.push(target.clone()),
            ValueType::Option(payload) => referenced_types_recursive(payload, found),
            ValueType::Collection(collection) => {
                referenced_types_recursive(collection.element(), found);
            }
            ValueType::Map(map) => referenced_types_recursive(map.values(), found),
            _ => {}
        }
    }

    /// The old recursive body of `parameter_target`.
    fn parameter_target_recursive(value_type: &ValueType) -> Option<EffectiveId> {
        match value_type {
            ValueType::Reference(target) => Some(target.clone()),
            ValueType::Option(payload) => parameter_target_recursive(payload),
            _ => None,
        }
    }

    /// Every wrapper stack up to four levels over a reference and over a
    /// non-reference base.
    fn shapes() -> Vec<ValueType> {
        let (bounds, storage) = deep_context();
        let copy = |value_type: &ValueType| {
            value_type
                .checked_copy(&bounds, &storage)
                .expect("a test type descriptor copy")
        };
        let mut found = vec![ValueType::Reference(object("A")), ValueType::Integer];
        let mut frontier: Vec<ValueType> = found.iter().map(copy).collect();
        for _ in 0..4 {
            frontier = frontier
                .iter()
                .flat_map(|inner| {
                    (0..3).map(|wrapper| wrap(wrapper, copy(inner), &bounds, &storage))
                })
                .collect();
            found.extend(frontier.iter().map(copy));
        }
        found
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_referenced_types_matches_recursive() {
        let shapes = shapes();
        assert!(shapes.len() > 200);
        for shape in &shapes {
            let (mut new, mut old) = (Vec::new(), Vec::new());
            referenced_types(shape, &mut new);
            referenced_types_recursive(shape, &mut old);
            assert_eq!(new, old, "{shape:?}");
        }
        // The found list is appended to, in order.
        let mut found = vec![object("Before")];
        referenced_types(&shapes[0], &mut found);
        assert_eq!(found, vec![object("Before"), object("A")]);
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_referenced_types_deep() {
        on_small_stack(|| {
            let (bounds, storage) = deep_context();
            let mut deep = ValueType::Reference(object("A"));
            for level in 0..DEPTH {
                deep = wrap(level % 3, deep, &bounds, &storage);
            }
            let mut found = Vec::new();
            referenced_types(&deep, &mut found);
            assert_eq!(found, vec![object("A")]);
        });
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_parameter_target_matches_recursive() {
        for shape in shapes() {
            assert_eq!(
                parameter_target(&shape),
                parameter_target_recursive(&shape),
                "{shape:?}"
            );
        }
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_parameter_target_deep() {
        on_small_stack(|| {
            let (bounds, storage) = deep_context();
            let mut deep = ValueType::Reference(object("A"));
            for _ in 0..DEPTH {
                deep = wrap(0, deep, &bounds, &storage);
            }
            assert_eq!(parameter_target(&deep), Some(object("A")));
        });
    }
}
