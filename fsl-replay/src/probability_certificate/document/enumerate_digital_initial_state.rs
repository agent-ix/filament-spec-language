    let caps = place_caps(timed, key_scale)?;
    let mut initial = match starts {
        Some(states) => states.to_vec(),
        None => timed.initial()?,
    };
    if initial.len() != 1 {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let state = initial.pop().ok_or(ProbabilityDocumentError::Unsupported)?;
    let (phase, elapsed) = match watch {
        Watch::Window(window) => window.first(system, binding, state.discrete(), cancel)?,
        _ => watch.observe(
            system,
            binding,
            state.discrete(),
            watch.start(),
            0,
            deadline,
            false,
            cancel,
        )?,
    };
    let first = RegionState {
        timed: state,
        elapsed,
        phase,
        tail: DigitalTail::Running,
        tied: Vec::new(),
    };
    let first_key = digital_key(
        system,
        timed,
        binding,
        &first,
        &caps,
        key_scale,
        deadline,
        Some(&mut window::Arithmetic {
            limits,
            meter,
            storage,
            cancel,
        }),
    )?;
    reserve_storage(
        storage,
        first_key
            .as_bytes()
            .len()
            .saturating_add(std::mem::size_of::<(ProbabilityProductKey, RegionState)>()),
        limits,
    )?;
    let mut pending = VecDeque::from([first_key.clone()]);
    let mut reached = BTreeMap::from([(first_key.clone(), first)]);
    let mut states = BTreeMap::new();
    let mut scheduler_actions = BTreeMap::new();
