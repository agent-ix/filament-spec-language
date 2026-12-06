---
id: SR-022
title: "Evidence review of QSL-4273 linked assembly subject"
type: SpecReview
analysis: evidence
scope: "spec/functional/FR-350-run-the-conformance-corpus-against-fsl.md (AC-73)"
review_set: subset
---

## Summary

The new acceptance criterion names `Test`, which matches the required public-route invocation and independent expected-value comparison. The deterministic Quoin advisor was unavailable because the installed Quoin 0.38.4 fails to load the installed spec-objects-safety 0.4.1 module; direct method assessment is recorded as judgement.

## Findings

| ID | Severity | Summary | Refs |
| --- | --- | --- | --- |
| FND-003 | low | Direct judgement: `Test` is appropriate for route admission and typed result comparison; catalog advice could not run because of the reported CLI/module mismatch. | FR-350-AC-73 |
