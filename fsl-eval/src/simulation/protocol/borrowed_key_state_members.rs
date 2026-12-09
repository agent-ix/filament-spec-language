{
        let mut members = Vec::new();
        scope.push(&mut members, ("type", Part::Text("simulation-state")))?;
        scope.push(&mut members, ("semantic", Part::Semantic(&state.model)))?;
        scope.push(&mut members, ("control", Part::Map(control)))?;
        scope.push(&mut members, ("queues", Part::Map(queues)))?;
        scope.push(&mut members, ("roles", Part::Map(roles)))?;
        scope.push(&mut members, ("observations", Part::Map(observations)))?;
        scope.push(&mut members, ("bounds", Part::Map(bounds)))?;
}
