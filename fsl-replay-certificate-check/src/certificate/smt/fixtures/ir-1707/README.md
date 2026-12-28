# Original solver queries

The checker qualification compares each capture with the original SMT-LIB
bytes before checking any proof commands.

- `induction-base.smt2` and `induction-step.smt2` are the depth-one framed
  temporal obligation in Codegen's IR-33 runtime corpus. The original
  certification and native nine-state exhaustion were checked together.
  The inputs come from that corpus's retained cvc5 1.4.2 capture.
- `base.query.smt2` and `step-0.query.smt2` through
  `step-6.query.smt2` are the Base and ordered step queries from Codegen's
  `production_refinement_live_solver_handoff_reaches_fsl_checker` fixture.
  Codegen checks these bytes against the original checked refinement through
  FSL's certificate entry.

The qualification reads the proof bytes and UNSAT framing from the original
bounded solver output.
