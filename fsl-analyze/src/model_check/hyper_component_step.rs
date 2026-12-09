fn component_step(step: &ComponentStep, post: fsl_eval::simulation::StateKey) -> Option<HyperStep> {
    match step {
        ComponentStep::Model(taken) => Some(HyperStep::Model(ModelStep {
            transition: taken.clone(),
            post_state: post,
            delay: None,
        })),
        ComponentStep::Stutter => Some(HyperStep::TerminalStutter),
        ComponentStep::Stay => None,
    }
}
