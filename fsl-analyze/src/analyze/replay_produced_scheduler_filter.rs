{
    if monitor.is_some() || measure {
        // A finite-horizon policy only needs entries for represented choices.
        // The unbounded producer retains its continuation policy contract.
        let mut used = std::collections::BTreeSet::new();
        for path in &paths {
            let mut key = &initial_key;
            for step in &path.steps {
                used.insert(key.clone());
                key = &step.post_key;
            }
        }
        scheduler.retain(|(key, _)| used.contains(key) || residual_used.contains(key));
    }
}
