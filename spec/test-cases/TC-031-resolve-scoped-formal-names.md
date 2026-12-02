---
id: TC-031
title: "Resolve lexical and formal declaration occurrences"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-013
    type: verifies
---

## Description

Resolve lexical and formal declaration occurrences. Integration/property controls, priority P1. Traces: FR-013-AC-3.
Authored before implementation; now executed with the public link API and actual IR constructors.

## Test Procedure

Construct valid acyclic nested records, an optional record, a bounded collection, an enum and explicit values through IR constructors. Link native field chains, enum literals, let-bound records and quantifier variables. Exercise shadowing, an initializer outside its own new scope, sibling scope isolation, missing values/fields/variants, an ambiguous conditional receiver shape, and an unresolved bare name in a literal-skipped Boolean operand.

## Expected Results

Occurrences identify their exact formal owner or native binding-name span. Shadowing selects the nearest binding without leaking. Missing or unresolvable fields and qualified/formal names refuse atomically; the link stage alone makes no typing or definedness judgment. A qualified member reference whose qualifier names no type, alias or declaration refuses `missing_declaration`; one whose qualifier names a declared enum that lacks the case refuses `ill_typed` (FR-317-AC-6). The literal-skipped Boolean operand still checks an unresolved bare name and refuses `ill_typed` (FSpec FR-006-AC-5).
