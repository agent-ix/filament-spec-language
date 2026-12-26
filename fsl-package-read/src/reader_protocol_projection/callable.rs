// SPDX-License-Identifier: AGPL-3.0-or-later
//! The existing callable projection borrowing its invocation's native input.

use super::*;
use ix_trace_rs::implements;
use crate::{BareSelectionFailure, CallableReadFailure, SlotSelectionFailure};

impl BareWalker<'_> {
    #[implements("FR-752-AC-26", "FR-753-AC-11")]
    pub(crate) fn project_callable_in_world(
        &self,
        function: &crate::ValueFunction,
        world: &crate::BareWorld,
    ) -> Result<Option<ReaderProtocolProjection>, CallableReadFailure> {
        let native = self
            .index
            .native
            .expect("the callable entry lends its original native context");
        let parameters = self.function_parameters(&function.node, &function.declaration)?;
        let Some(parameters) = parameters else {
            return Ok(None);
        };
        let built = (|| {
            let selected = native
                .node(self.index.admitted, &function.node)
                .map_err(BuildError::from)?
                .ok_or_else(|| fault("reader-selected-callable-is-admitted"))?;
            let selected_key = native
                .key(&self.index.graph, &function.node)
                .map_err(BuildError::from)?;
            let funding = MapFunding::Native(native);
            for (position, parameter) in parameters.iter().enumerate() {
                native.work(1).map_err(BuildError::from)?;
                if self.unrepresented_callable_type(&parameter.value_type, world)? {
                    return Ok(Err(BareSelectionFailure::FunctionParameterType {
                        position,
                        view: self.callable_missing_type(&selected_key, native)?,
                    }));
                }
            }
            let (arguments, body) = self.callable_parts(selected)?;
            native.work(arguments.len()).map_err(BuildError::from)?;
            let CheckedTerm::Reference { target } = body else {
                return Err(fault("reader-function-body-has-checked-identity").into());
            };
            let result_type = match node_value_type(&self.index.types(), target) {
                Ok(value) => value,
                Err(TypeError::Unsupported) => {
                    return Ok(Err(BareSelectionFailure::FunctionResultType {
                        function: self.callable_name(selected, funding)?,
                        view: self.callable_missing_type(&selected_key, native)?,
                    }))
                }
                Err(original) => return Err(original.into()),
            };
            if self.unrepresented_callable_type(&result_type, world)? {
                return Ok(Err(BareSelectionFailure::FunctionResultType {
                    function: self.callable_name(selected, funding)?,
                    view: self.callable_missing_type(&selected_key, native)?,
                }));
            }
            let projection = self.index.project_function(&selected.node_id)?;
            if projection.has_unrepresented_types_funded(world.types(), funding)? {
                return Ok(Err(BareSelectionFailure::Unsupported(
                    self.callable_missing_type(&selected_key, native)?,
                )));
            }
            native.work(0).map_err(BuildError::from)?;
            Ok(Ok(projection))
        })();
        // A stopped lookup is never reinterpreted by unsupported/equality recovery.
        if let Some(original) = native.take_failure() {
            return Err(CallableReadFailure::Preparation(original));
        }
        match built {
            Ok(Ok(projection)) => Ok(Some(projection)),
            Ok(Err(selection)) => Err(CallableReadFailure::Selection(selection)),
            Err(BuildError::Fault(original)) => Err(CallableReadFailure::Selection(
                SlotSelectionFailure::Fault(original).into(),
            )),
            Err(original) => {
                let selected = native
                    .node(self.index.admitted, &function.node)
                    .map_err(BuildError::from);
                let classified = match selected {
                    Ok(Some(selected)) => self.callable_failure(selected, original),
                    Ok(None) => Err(fault("reader-selected-callable-is-admitted").into()),
                    Err(original) => Err(original),
                };
                if let Some(original) = native.take_failure() {
                    return Err(CallableReadFailure::Preparation(original));
                }
                Err(CallableReadFailure::Selection(match classified {
                    Ok(selection) => selection,
                    Err(original) => return Err(self.callable_read_failure(original)),
                }))
            }
        }
    }

    #[implements("FR-752-AC-26")]
    fn callable_parts<'a>(
        &self,
        selected: &'a CheckedSemanticNodeV2,
    ) -> Result<(&'a [CheckedTerm], &'a CheckedTerm), BuildError> {
        let native = self.index.native.expect("native callable reader");
        if let CheckedTerm::Aggregate { members, .. } = &selected.body {
            native.work(members.len()).map_err(BuildError::from)?;
        }
        function_parts(&selected.body)
            .ok_or_else(|| fault("reader-pure-function-has-checked-body").into())
    }

    #[implements("FR-752-AC-26", "FR-753-AC-11")]
    fn callable_read_failure(&self, mut original: BuildError) -> CallableReadFailure {
        let native = self.index.native.expect("native callable reader");
        loop {
            if let Some(original) = native.take_failure() {
                return CallableReadFailure::Preparation(original);
            }
            let selection = match original {
                BuildError::Fault(original) => SlotSelectionFailure::Fault(original).into(),
                BuildError::Stopped(stop) => BareSelectionFailure::stopped("callable-read")(stop),
                BuildError::Equality(original) => BareSelectionFailure::Equality(original),
                BuildError::Preparation => {
                    SlotSelectionFailure::Fault(fault("callable-body-read-retains-original-stop"))
                        .into()
                }
                BuildError::Suspended => SlotSelectionFailure::Fault(fault(
                    "reader-function-projection-resolves-its-suspensions",
                ))
                .into(),
                BuildError::Unsupported { reason, node } => {
                    let retained = native
                        .key(&self.index.graph, &node)
                        .and_then(|key| self.callable_view(&key, reason, native));
                    match retained {
                        Ok(view) => BareSelectionFailure::Unsupported(view),
                        // TypeError's existing conversion forwards a real Fault or
                        // the preparation unwind; neither re-enters this semantic arm.
                        Err(failure) => {
                            original = failure.into();
                            continue;
                        }
                    }
                }
            };
            return CallableReadFailure::Selection(selection);
        }
    }

    #[implements("FR-752-AC-26")]
    fn callable_name(
        &self,
        selected: &CheckedSemanticNodeV2,
        funding: MapFunding<'_>,
    ) -> Result<String, BuildError> {
        match &selected.declaration {
            Some(declaration) => funding.text(
                declaration
                    .qualified_name
                    .last()
                    .ok_or_else(|| fault("reader-function-name-is-admitted"))?,
            ),
            None if selected.owner.is_some() => Ok(String::new()),
            None => Err(fault("reader-function-name-is-admitted").into()),
        }
    }

    #[implements("FR-752-AC-26")]
    fn callable_missing_type(
        &self,
        key: &NodeKey,
        native: &dyn native_index::NativeLookup,
    ) -> Result<Box<UnsupportedView>, TypeError> {
        self.callable_view(key, UnsupportedReason::MissingTypeRepresentation, native)
    }

    #[implements("FR-752-AC-26")]
    fn callable_view(
        &self,
        key: &NodeKey,
        reason: UnsupportedReason,
        native: &dyn native_index::NativeLookup,
    ) -> Result<Box<UnsupportedView>, TypeError> {
        let package = native.text(self.index.admitted.name())?;
        let key = native.copy_node(key)?;
        native.storage(1, std::mem::size_of::<UnsupportedView>())?;
        native.permit(std::mem::size_of::<UnsupportedView>())?;
        Ok(Box::new(UnsupportedView {
            package,
            locus: ViewLocus::node(key),
            reason,
        }))
    }

    #[implements("FR-752-AC-26")]
    fn unrepresented_callable_type(
        &self,
        value: &ValueType,
        world: &crate::BareWorld,
    ) -> Result<bool, BuildError> {
        let native = self.index.native.expect("native callable reader");
        Ok(
            crate::bare_slot::contains_nested_population_using(
                value,
                world.types(),
                Some(native),
                native.bounds(),
                native.storage_budget(),
            )
                .map_err(BuildError::from)?
                || !world
                    .types()
                    .runtime_type_is_representable(value, native.bounds(), native.storage_budget())?,
        )
    }

    fn callable_failure(
        &self,
        selected: &CheckedSemanticNodeV2,
        original: BuildError,
    ) -> Result<BareSelectionFailure, BuildError> {
        let native = self.index.native.expect("native callable reader");
        if let BuildError::Fault(original) = original {
            return Ok(SlotSelectionFailure::Fault(original).into());
        }
        if let Some(original) =
            preparation::equality::refusal_native(&self.index, &selected.node_id, native)?
        {
            return Ok(BareSelectionFailure::Equality(original));
        }
        match original {
            BuildError::Equality(original) => Ok(BareSelectionFailure::Equality(original)),
            BuildError::Unsupported { reason, node } => {
                let (parameters, body) = self.callable_parts(selected)?;
                let mut parameter_position = None;
                for (position, parameter) in parameters.iter().enumerate() {
                    native.work(1).map_err(BuildError::from)?;
                    if let CheckedTerm::Reference { target } = parameter {
                        if native
                            .compare_ids(target, &node)
                            .map_err(BuildError::from)?
                            .is_eq()
                        {
                            parameter_position = Some(position);
                            break;
                        }
                    }
                }
                let body_is_node = match body {
                    CheckedTerm::Reference { target } => native
                        .compare_ids(target, &node)
                        .map_err(BuildError::from)?
                        .is_eq(),
                    _ => false,
                };
                let position = function_type_position(&reason, parameter_position, body_is_node);
                let key = native
                    .key(&self.index.graph, &node)
                    .map_err(BuildError::from)?;
                let view = self.callable_view(&key, reason, native)?;
                Ok(match position {
                    Some(FunctionTypePosition::Parameter(position)) => {
                        BareSelectionFailure::FunctionParameterType { position, view }
                    }
                    Some(FunctionTypePosition::Result) => {
                        BareSelectionFailure::FunctionResultType {
                            function: self.callable_name(selected, MapFunding::Native(native))?,
                            view,
                        }
                    }
                    None => BareSelectionFailure::Unsupported(view),
                })
            }
            BuildError::Fault(original) => Ok(SlotSelectionFailure::Fault(original).into()),
            BuildError::Stopped(stop) => Ok(BareSelectionFailure::stopped("callable-read")(stop)),
            BuildError::Preparation => Err(BuildError::Preparation),
            BuildError::Suspended => {
                Err(fault("reader-function-projection-resolves-its-suspensions").into())
            }
        }
    }
}
