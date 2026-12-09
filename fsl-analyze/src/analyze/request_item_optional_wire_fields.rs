        if let Some(trace) = &self.options.trace {
            item.insert(
                "trace".to_owned(),
                json!({"authority": trace.authority, "identity": trace.identity}),
            );
        }
        if let Some(traces) = &self.options.traces {
            item.insert(
                "traces".to_owned(),
                json!({"authority": traces.authority, "identity": traces.identity}),
            );
        }
        if let Some(recording) = &self.options.recording {
            item.insert(
                "recording".to_owned(),
                json!({"authority": recording.authority, "identity": recording.identity}),
            );
        }
        if let Some(root) = &self.options.assessed_root {
            item.insert("assessed_root".to_owned(), root.clone());
        }
        if let Some(instance) = &self.options.execution_instance {
            item.insert(
                "execution_instance".to_owned(),
                serde_json::to_value(instance)?,
            );
        }
        if let Some(bindings) = &self.options.workflow_bindings {
            item.insert(
                "workflow_bindings".to_owned(),
                serde_json::to_value(bindings)?,
            );
        }
        if let Some(population) = &self.options.population {
            item.insert("population".to_owned(), population.clone());
        }
        if let Some(assessment) = &self.options.assessment {
            item.insert("assessment".to_owned(), json!(assessment.word()));
        }
        if let Some(max_cases) = self.options.max_cases {
            item.insert(
                "check".to_owned(),
                json!({"limits": {"max_cases": max_cases.get()}}),
            );
        }
