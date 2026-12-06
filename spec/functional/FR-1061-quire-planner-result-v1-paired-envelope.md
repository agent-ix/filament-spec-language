---
id: FR-1061
title: "Pair a planner settlement request with its result"
type: data_schema
object: data_schema
---
# [FR-1061] quire.planner-result/v1

## Properties

| Field | Type | Multiplicity | Constraints |
|---|---|---|---|
| format | String | 1..1 | pattern: /^quire\.planner-result\/v1$/ |
| request | JsonObject | 1..1 | |
| result | JsonObject | 1..1 | |

The `request` object's `format` is exactly
`filament.planner-settlement/v1`; its remaining members are exactly the
complete request admitted under FSpec FR-492. The `result` object's `format`
is exactly `filament.planner-result/v1`; its remaining members are exactly
the result produced from `request` under FSpec FR-492. This schema does not
redefine either FSpec record.

## Schema

```json
{
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "title": "quire.planner-result/v1",
  "type": "object",
  "required": ["format", "request", "result"],
  "properties": {
    "format": { "const": "quire.planner-result/v1" },
    "request": {
      "type": "object",
      "properties": { "format": { "const": "filament.planner-settlement/v1" } },
      "required": ["format"],
      "additionalProperties": true
    },
    "result": {
      "type": "object",
      "properties": { "format": { "const": "filament.planner-result/v1" } },
      "required": ["format"],
      "additionalProperties": true
    }
  },
  "additionalProperties": false
}
```
