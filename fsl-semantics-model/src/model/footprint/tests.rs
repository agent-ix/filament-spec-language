// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
#[cfg(test)]
mod funded_population_tests {
    use super::*;
    use filament_exact::{
        Cancel, Charge, ChargePoint, Integer, IntegerDecimalBudget, ReservationDenied, ScalarLimits,
    };
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticUsage};
    use fsl_foundation::Setting;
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
        let package = crate::model::intake::read_domain_package(selection, &document).unwrap();
        let limits = crate::model::accounting::ModelNormalizationLimits::default();
        let crate::model::normalize::NormalizeOutcome::Completed(view) =
            crate::model::normalize::normalize(&package, limits)
        else {
            panic!("real model fixture normalizes");
        };
        let types = TypeEnvironment::default();
        StateModel::from_views([view], &types, limits)
    }

    fn limits(work: u64) -> ScalarLimits {
        ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
            work_units: work,
            result_units: 64,
            projection_bytes: 1_000_000,
        }
    }

    /// Borrows this test's actual request owner; no synthetic success meter.
    struct Admission<'owner> {
        owner: &'owner DiagnosticBudget,
        first: Option<BudgetStop>,
    }

    impl Admission<'_> {
        fn admitted(&mut self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
            if self.first.is_some() {
                return Err(ReservationDenied);
            }
            match result {
                Ok(()) => Ok(()),
                Err(stop) => {
                    self.first = Some(stop);
                    Err(ReservationDenied)
                }
            }
        }
    }

    impl filament_exact::Reservation for Admission<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            if self.first.is_some() {
                return Err(ReservationDenied);
            }
            let result = self
                .owner
                .retain(u64::try_from(bytes).expect("native fixture length fits u64"));
            self.admitted(result)
        }
    }

    impl IntegerDecimalBudget for Admission<'_> {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            if self.first.is_some() {
                return Err(ReservationDenied);
            }
            let result = self
                .owner
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)));
            self.admitted(result)
        }
    }

    impl FootprintBudget for Admission<'_> {
        fn admit_node_comparisons(
            &mut self,
            _left: &NodeKey,
            _right: &NodeKey,
            _count: usize,
        ) -> Result<(), ReservationDenied> {
            unreachable!("population metadata uses actual declaration text, not opaque nodes")
        }
    }

    fn collect<'model>(
        model: &'model StateModel,
        retained: u64,
        work: u64,
    ) -> (
        Result<Vec<PopulationTypes<'model>>, FootprintDerivationError>,
        DiagnosticUsage,
        Option<BudgetStop>,
    ) {
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(retained, limits(work), &request);
        let mut admission = Admission {
            owner: &owner,
            first: None,
        };
        let result = populations_with_budget(model, &FootprintAdmission::new(&mut admission));
        (result, owner.usage(), admission.first)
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

    /// Metadata component control, not complete producer/H acceptance.
    #[trace("FR-226-AC-13", "FR-155-AC-7")]
    #[test]
    fn population_metadata_retains_original_ids_and_ordinary_order_at_exact_storage_bound() {
        let model = model();
        let (result, usage, stopped) = collect(&model, 1_000_000, 1_000_000);
        let actual = result.expect("sufficient real diagnostic owner");
        assert!(stopped.is_none());
        assert_owner_rows(&model, &actual);
        assert!(actual[0].key.node.ends_with("/config_history"));
        assert!(actual[1].key.node.ends_with("/z_history"));
        assert!(usage.retained_bytes > 0);
        for bound in [
            0,
            usage.retained_bytes - 1,
            usage.retained_bytes,
            usage.retained_bytes + 1,
        ] {
            let (result, used, stopped) = collect(&model, bound, 1_000_000);
            if bound < usage.retained_bytes {
                assert!(matches!(result, Err(FootprintDerivationError::Denied)));
                let Some(BudgetStop::Limit(stop)) = stopped else {
                    panic!("original retained-byte stop");
                };
                assert_eq!(stop.setting(), Setting::AnalysisRetainedBytes);
                assert_eq!(stop.configured_bound(), bound);
                assert!(used.retained_bytes <= bound);
            } else {
                assert_owner_rows(
                    &model,
                    &result.expect("exact storage admits native metadata"),
                );
                assert!(stopped.is_none());
                assert_eq!(used, usage);
            }
        }
    }

    /// Work is independently bounded on the same native metadata derivation.
    #[trace("FR-226-AC-13", "FR-155-AC-7")]
    #[test]
    fn population_metadata_work_denial_preserves_the_original_owner_record() {
        let model = model();
        let (_, usage, _) = collect(&model, 1_000_000, 1_000_000);
        assert!(usage.work_units > 0);
        for bound in [
            0,
            usage.work_units - 1,
            usage.work_units,
            usage.work_units + 1,
        ] {
            let (result, used, stopped) = collect(&model, 1_000_000, bound);
            if bound < usage.work_units {
                assert!(matches!(result, Err(FootprintDerivationError::Denied)));
                let Some(BudgetStop::Accounting(original)) = stopped else {
                    panic!("original native work denial");
                };
                assert_eq!(original.limit, bound);
                assert!(used.work_units <= bound);
            } else {
                assert_owner_rows(&model, &result.expect("exact work admits native metadata"));
                assert!(stopped.is_none());
                assert_eq!(used, usage);
            }
        }
    }
    /// Native expression-location equality is checked independently from its
    /// old Ord implementation, including distinct but equal parent chains.
    #[trace("FR-226-AC-13", "FR-155-AC-5")]
    #[test]
    fn native_observation_location_lookup_is_funded_without_path_materialization() {
        use filament_semantic_value::location::ExpressionOwner;
        let owner = || ExpressionOwner::StateClause {
            clause: "step/post".repeat(8),
            index: 7,
        };
        let left = Location::at(owner(), &[4, 2, 9, 1]);
        let equal = Location::at(owner(), &[4, 2, 9, 1]);
        let unequal = Location::at(owner(), &[4, 2, 8, 1]);
        assert!(!left.shares_chain_with(&equal));
        let run = |right: &Location, bound| {
            let request = Cancel::new();
            let budget = DiagnosticBudget::new(1_000_000, limits(bound), &request);
            let mut admission = Admission {
                owner: &budget,
                first: None,
            };
            let result = location_equal_with_work(&left, right, &mut |units| admission.work(units));
            (result, budget.usage(), admission.first)
        };
        let (actual, usage, stopped) = run(&equal, 1_000_000);
        assert_eq!(actual, Ok(left == equal));
        assert!(stopped.is_none());
        assert!(usage.work_units > 0);
        assert_eq!(run(&unequal, 1_000_000).0, Ok(left == unequal));
        for bound in [
            0,
            usage.work_units - 1,
            usage.work_units,
            usage.work_units + 1,
        ] {
            let (result, used, stopped) = run(&equal, bound);
            if bound < usage.work_units {
                assert!(result.is_err());
                let Some(BudgetStop::Accounting(original)) = stopped else {
                    panic!("original native diagnostic work denial");
                };
                assert_eq!(original.limit, bound);
                assert!(used.work_units <= bound);
            } else {
                assert_eq!(result, Ok(true));
                assert!(stopped.is_none());
                assert_eq!(used, usage);
            }
        }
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
            &types,
            ModelNormalizationLimits::default(),
        );
        let reader = Reader::new(&types, &model).expect("an empty model has no populations");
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
        ) -> Result<(), FootprintRefusal> {
            let unsupported = || FootprintRefusal::UnsupportedForm {
                clause: scope.name.to_owned(),
                form: "function call",
            };
            let Some(body) = call.callee(self.graph, index) else {
                return Err(unsupported());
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
        ) -> Result<(), FootprintRefusal> {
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
                            reads.extend(self.populations_relating(target).map(|population| {
                                (
                                    SymbolicLocation::AnyMembership {
                                        population: population.clone(),
                                    },
                                    observation,
                                )
                            }));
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
                            return Err(unsupported("dispatched call"));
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
                            reads.extend(self.populations_relating(target).map(|population| {
                                (
                                    SymbolicLocation::AnyMembership {
                                        population: population.clone(),
                                    },
                                    observation,
                                )
                            }));
                        }
                    }
                    NodeKind::Local(slot)
                        if bindings.is_empty() && scope.binds_result && *slot == 1 =>
                    {
                        let mut targets = Vec::new();
                        referenced_types(node.value_type(), &mut targets);
                        for target in targets {
                            reads.extend(self.populations_relating(target).map(|population| {
                                (
                                    SymbolicLocation::AnyMembership {
                                        population: population.clone(),
                                    },
                                    Observation::Post,
                                )
                            }));
                        }
                    }
                    NodeKind::ImportedCall { .. } => return Err(unsupported("function call")),
                    NodeKind::ReachesEnd { .. } => {
                        return Err(unsupported("relationship reachability"))
                    }
                    NodeKind::ProtocolReference { .. } => {
                        return Err(unsupported("protocol reference"))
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
        EffectiveId::new(None, filament_exact::OriginalDeclarationKey::new("p", name))
    }

    /// `wrapper` (0 option, 1 sequence, 2 map) around `inner`.
    fn wrap(wrapper: usize, inner: ValueType) -> ValueType {
        match wrapper {
            0 => ValueType::Option(std::sync::Arc::new(inner)),
            1 => ValueType::collection(filament_exact::CollectionType::new(
                filament_exact::CollectionKind::Sequence,
                inner,
                None,
            )),
            _ => ValueType::Map(std::sync::Arc::new(
                filament_exact::MapType::new(ValueType::String, inner, None).expect("a leaf key"),
            )),
        }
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
        let mut found = vec![ValueType::Reference(object("A")), ValueType::Integer];
        let mut frontier = found.clone();
        for _ in 0..4 {
            frontier = frontier
                .iter()
                .flat_map(|inner| (0..3).map(|wrapper| wrap(wrapper, inner.clone())))
                .collect();
            found.extend(frontier.iter().cloned());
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
            let mut deep = ValueType::Reference(object("A"));
            for level in 0..DEPTH {
                deep = wrap(level % 3, deep);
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
            let mut deep = ValueType::Reference(object("A"));
            for _ in 0..DEPTH {
                deep = wrap(0, deep);
            }
            assert_eq!(parameter_target(&deep), Some(object("A")));
        });
    }
}
