        OpKind::Literal(value) => store_value(values, value.clone()),
        OpKind::MaterializeInteger => store_integer(values, integer_operand(op, values, a, 0)?),
        OpKind::FrameStart => {
            let index = call_arguments.len();
            call_arguments.push(Vec::new());
            call_argument_occurrences.push(Vec::new());
            call_slots.push(Vec::new());
            Ok(i64::try_from(index).unwrap_or(i64::MAX))
        }
