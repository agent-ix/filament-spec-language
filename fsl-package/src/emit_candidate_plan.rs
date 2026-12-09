    let graph = package.graph();
    let source_keys = source_declaration_key_rewrites(graph)?;
    let mut timed_models_by_source: BTreeMap<
        (String, NodeKey),
        Vec<&fsl_semantics::check::TimedModel>,
    > = BTreeMap::new();
    for timed in graph.timed_models() {
        timed_models_by_source
            .entry((timed.model().to_owned(), timed.model_node().clone()))
            .or_default()
            .push(timed);
    }
    // FSpec FR-490, FR-491: each guarantee and composition declaration is a
    // `correspondence` node beside the graph's own.
    let declared_forms: Vec<(SemanticNode, Location)> = graph
        .implementation_guarantees()
        .iter()
        .map(|guarantee| guarantee.semantic_node())
        .chain(
            graph
                .compositions()
                .iter()
                .map(|composition| composition.semantic_node()),
        )
        .collect();
    // FSpec FR-491: a component's subject and clauses are nodes of a
    // dependency, whose operands this package names by their position there.
    let mut foreign = ForeignNodes::of(package, limits)?;
    let abstraction = package
        .abstraction()
        .map(|relation| graph.abstraction_nodes(relation))
        .transpose()
        .map_err(EmitRefusal::Abstraction)?;
    let interned = interned_component_operands(package, graph, abstraction.as_ref(), &foreign)?;
    let candidates = candidates_of(
        ids,
        &foreign,
        graph,
        abstraction.as_ref(),
        &declared_forms,
        &interned,
    )?;
    let OmissionPlan {
        selected_dimension_packages,
        causes: omitted_causes,
        keys: omitted_keys,
        dropped,
        mut omitted,
    } = plan_omissions(ids, package, &candidates, decodes)?;
    let kept: Vec<&Candidate<'_>> = candidates
        .values()
        .enumerate()
        .filter(|(position, _)| !dropped.contains(position))
        .map(|(_, candidate)| candidate)
        .collect();
    if kept.is_empty()
        && graph.refinements().is_empty()
        && graph.inductions().is_empty()
        && graph.task_sets().claims().is_empty()
    {
        return Err(EmitRefusal::NothingToEmit { omitted });
    }
