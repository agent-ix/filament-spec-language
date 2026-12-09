{
            if window::undefined_payoff(
                keyed,
                &mut window::Arithmetic {
                    limits,
                    meter,
                    storage,
                    cancel,
                },
            )? {
                // No value: the item reads an undefined fraction here, which
                // only the undefined-path replay accepts.
                window.undefined.borrow_mut().insert(key.clone());
                insert_checker_state(
                    key,
                    CheckerState {
                        terminal: Some(false),
                        choices: Vec::new(),
                    },
                    &mut states,
                    storage,
                    limits,
                )?;
                continue;
            }
}
