---
id: TC-1053
title: "Bind a call's named values to a scalar application occurrence in operand order"
type: TC
relationships:
  - target: "ix://agent-ix/filament-spec-language/FR-367"
    type: verifies
  - target: "ix://agent-ix/filament-spec-language/FR-357"
    type: verifies
  - target: "ix://agent-ix/filament-spec-language/FR-100"
    type: verifies
---
# TC-1053: Bind a call's named values to a scalar application occurrence in operand order

## Description

Verify that `bind_scalar_operands` returns the operand values of one scalar
application occurrence in the application's argument order, independent of the
order the call lists its arguments, with the argument that fed each operand;
that it refuses a missing, extra, duplicate and mistyped argument with FR-100's
own refusals; and that it refuses an occurrence the claim does not own and an
operand it cannot bind.

Catches an operand order taken from the call's argument order, a vector
sorted or deduplicated by parameter name, an inline literal dropped from the
vector, a nested application operand bound by guess, a wrapped or saturated
`i64`, and a binding that evaluates the function.

## Test Procedure

Every unit starts with the complete-V1 header and one profile selection `v`.
Compile and emit each unit as FR-100's `run` does, admit the emitted bytes
once with `read_checked_package` under `admission_evidence`, then call
`bind_scalar_operands` over that admitted package with the stated `Call` and
`ScalarOccurrence`.

1. `function sub using v(a: Int[0, 9], b: Int[0, 9]): Int[-9, 9] pure { a - b }`:
   bind arguments listed `b = 2, a = 7`, then `a = 7, b = 2`; compile
   `b - a` as a second unit and bind the same values.
2. `a + 1`, `1 + a`, `a - a` and `-a` over `a: Int[0, 9]`, `a = 4`; and a
   package whose application holds an inline literal term.
3. For `sub`: leave `b` unbound; add an extra argument `c`; bind `a` twice;
   give `a` a Boolean; give `a` the integer `10`; then leave `b` unbound and
   give `a` a Boolean together; and, over a model unit, give a reference
   argument of a foreign model selection, of a foreign universe, and one
   absent from the complete population. Run the same `Call` through `run` and
   compare each refusal. A foreign type is not reachable from a
   source-compiled call, so that cause is verified on the shared admission
   function (TC-792).
4. For `sub`: an occurrence key the node lacks while another exists; a node of
   a second function `other` that shares the parameter nodes of `sub`; a node
   outside `sub`'s body; a node absent from the package; a
   `ScalarOccurrence.function` that differs from `Call.function`; and an
   equality application.
5. `function w using v(a: Integer): Integer pure { a + 1 }` and
   `function n using v(a: Int[0, 9]): Int[0, 12] pure { (a + 1) + 2 }`; bind
   the inner and the outer application of `n`; then resolve a hand-built
   operand naming the nested application's node against the compiled `n`.
6. `function big using v(a: Int[0, 100000000000000000000]): Int[0, 100000000000000000001] pure { a + 1 }`
   with `a = 9223372036854775807` and `a = 9223372036854775808`, and
   `a + 9223372036854775808` over `a: Int[0, 9]`.
7. `a + 1` with finite execution limits that stop evaluation at its `+`
   occurrence; bind the same occurrence while the run returns its typed stop.
   An `undefined` evaluation is not exercised for division by an unproved
   divisor, `reduce` over an unproved nonempty source and `sum` outside its
   domain, which the checker refuses statically. Not covered: none-value,
   ieee-not-finite.
8. Bind step 1's request twice, and the FR-357 claim for the same occurrence;
   compare `values()` with the claim's operand values.
9. For `sub`: admit the emitted bytes, drop the emitted unit and its bytes,
   then bind `b = 2, a = 7` over the admitted package.

## Expected Results

- Step 1: `[7, 2]` for both listings, provenance argument indices `1, 0` and
  `0, 1`, parameters `a` then `b`, each with its parameter node and level;
  `b - a` gives `[2, 7]`.
- Step 2: `[4, 1]` with an `InlineLiteral` second operand of range `(1, 1)`
  and no graph node for the literal; `[1, 4]`; `[4, 4]` from one argument
  index at two ordinals; `[4]`; an inline literal term of a hand-built
  operand list binds `InlineLiteral`.
- Step 3: `Err` with `UnboundParameter`, `UnknownParameter`,
  `DuplicateArgument`, `WrongValueKind`, `WrongValueKind`, and for the
  combined case FR-100's first refusal; `foreign_reference` with
  `foreign-model-selection` and `foreign-universe`;
  `dangling_reference`/`absent-target-in-complete-population`. Every one equals
  the refusal `run` returns, and no vector is returned.
- Step 4: `ScalarIdentity` with `Occurrence`, `Node`, `Node`, `Node`,
  `Function` and `Operator`, in that order; `other`'s application binds only
  under `Call.function = other`.
- Step 5: `Refused(Operands(UnboundedRange))`; the inner binds `[a, 1]`; the
  outer, compiled from source, returns `Refused(Operands(UnboundedRange))`;
  the hand-built nested-application operand returns
  `Refused(OperandNotParameter { ordinal: 0 })`; `lt` and its
  quantifier variant (`forall(x in deref(n).items: x + 1 > 0)` over a
  `Reference<M::Node>`) return `Refused(OperandNotArgument)` at ordinal 0 with the
  binder's name and level.
- Step 6: `[9223372036854775807, 1]` binds despite the range endpoint beyond
  `i64`; the next value and the literal `9223372036854775808` return
  `Refused(OperandNotNative)` at their ordinals.
- Step 7: `Bound` with `[4, 1]` though `run` returns the typed value or
  storage-limit stop at `+`, naming its setting, bound, needed amount and
  location.
- Step 8: equal results; `values()` equals the claim's ordered operand values.
- Step 9: `[7, 2]`, bound with no emitted byte left to read.
