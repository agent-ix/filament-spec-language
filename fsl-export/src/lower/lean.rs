// SPDX-License-Identifier: AGPL-3.0-or-later
//! Render a lowered model and its obligations as Lean 4 declarations.

use super::{
    define, define_at_region, enum_member_name, enum_type_name, frame_fields, parameters,
    range_conditions, record_literal, refuse, scalars, snapshot_rows, temporal, Definition, Input,
    Kind, Lower,
};
use crate::{mangle, Target};
use ix_trace_rs::implements;

#[implements("FSpec-FR-812-AC-6")]
pub(super) fn emit(input: &Input<'_>, out: &mut Vec<Definition>) -> Lower<()> {
    lean_float64(input, out)?;
    lean_enum_types(input, out)?;
    lean_state_types(input, out)?;
    lean_behaviour(input, out)
}

#[implements("FSpec-FR-812-AC-6")]
fn lean_float64(input: &Input<'_>, out: &mut Vec<Definition>) -> Lower<()> {
    let objects = input.objects;
    let has_float64 = objects.iter().any(|object| {
        object
            .fields
            .iter()
            .any(|field| matches!(field.kind, Kind::Float64))
            || object.operations.iter().any(|operation| {
                operation
                    .params
                    .iter()
                    .any(|param| matches!(param.kind, Kind::Float64))
            })
    }) || input
        .operations
        .iter()
        .flatten()
        .flat_map(|operation| operation.pre.iter().chain(&operation.post))
        .any(|&e| input.show.exprs.uses_float64(e))
        || input
            .clauses
            .iter()
            .any(|&(_, _, _, clause)| input.show.exprs.uses_float64(clause))
        || input.temporals.iter().any(|clause| {
            clause
                .defs
                .iter()
                .chain(&clause.cur)
                .chain(&clause.next)
                .any(|&e| input.show.exprs.uses_float64(e))
        });
    if has_float64 {
        out.push(define(
            input.first,
            Some("F".to_owned()),
            "inductive F where\n  | finite (negative : Bool) (significand : Nat) (exponent : Int)\n  | inf (negative : Bool)\n  | nan (bits : String)\n  deriving BEq, DecidableEq".to_owned(),
            None,
        ));
        out.push(define(
            input.first,
            Some("F_float64_hex_lower".to_owned()),
            "def F_float64_hex_lower (c : Char) : Prop := c ∈ \"0123456789abcdef\".toList"
                .to_owned(),
            None,
        ));
        out.push(define(
            input.first,
            Some("F_float64_nan_bits".to_owned()),
            "def F_float64_nan_bits (bits : String) : Prop :=\n  match bits.toList with\n  | [sign, e1, e2, e3, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12] =>\n      F_float64_hex_lower sign /\\ sign ∈ \"7f\".toList /\\ e1 = 'f' /\\ e2 = 'f' /\\ F_float64_hex_lower e3 /\\\n      F_float64_hex_lower f1 /\\ F_float64_hex_lower f2 /\\ F_float64_hex_lower f3 /\\ F_float64_hex_lower f4 /\\\n      F_float64_hex_lower f5 /\\ F_float64_hex_lower f6 /\\ F_float64_hex_lower f7 /\\ F_float64_hex_lower f8 /\\\n      F_float64_hex_lower f9 /\\ F_float64_hex_lower f10 /\\ F_float64_hex_lower f11 /\\ F_float64_hex_lower f12 /\\\n      (e3 ≠ '0' \\/ f1 ≠ '0' \\/ f2 ≠ '0' \\/ f3 ≠ '0' \\/ f4 ≠ '0' \\/ f5 ≠ '0' \\/ f6 ≠ '0' \\/ f7 ≠ '0' \\/ f8 ≠ '0' \\/ f9 ≠ '0' \\/ f10 ≠ '0' \\/ f11 ≠ '0' \\/ f12 ≠ '0')\n  | _ => False".to_owned(),
            None,
        ));
        out.push(define(
            input.first,
            Some("F_float64_flip_sign_char".to_owned()),
            "def F_float64_flip_sign_char (sign : Char) : Char :=\n  match sign with\n  | '0' => '8' | '1' => '9' | '2' => 'a' | '3' => 'b'\n  | '4' => 'c' | '5' => 'd' | '6' => 'e' | '7' => 'f'\n  | '8' => '0' | '9' => '1' | 'a' => '2' | 'b' => '3'\n  | 'c' => '4' | 'd' => '5' | 'e' => '6' | 'f' => '7'\n  | other => other".to_owned(),
            None,
        ));
        out.push(define(
            input.first,
            Some("F_float64_neg_nan".to_owned()),
            "def F_float64_neg_nan (bits : String) : String :=\n  match bits.toList with\n  | sign :: rest => String.ofList (F_float64_flip_sign_char sign :: rest)\n  | [] => bits".to_owned(),
            None,
        ));
        out.push(define(
            input.first,
            Some("F_float64_values".to_owned()),
            "def F_float64_values (x : F) : Prop :=\n  match x with\n  | .finite _ significand exponent =>\n      (significand = 0 /\\ exponent = -1074) \\/\n      (1 <= significand /\\ significand < 4503599627370496 /\\ exponent = -1074) \\/\n      (4503599627370496 <= significand /\\ significand <= 9007199254740991 /\\ -1074 <= exponent /\\ exponent <= 971)\n  | .inf _ => True\n  | .nan bits => F_float64_nan_bits bits".to_owned(),
            None,
        ));
        out.push(define(
            input.first,
            Some("F_float64_eq".to_owned()),
            "def F_float64_eq (a b : F) : Prop :=\n  match a, b with\n  | .nan _, _ | _, .nan _ => False\n  | .finite signA sigA expA, .finite signB sigB expB =>\n      if sigA = 0 /\\ sigB = 0 then True else signA = signB /\\ sigA = sigB /\\ expA = expB\n  | .inf signA, .inf signB => signA = signB\n  | _, _ => False".to_owned(),
            None,
        ));
        out.push(define(
            input.first,
            Some("F_float64_neg".to_owned()),
            "def F_float64_neg (x : F) : F :=\n  match x with\n  | .finite negative significand exponent => .finite (!negative) significand exponent\n  | .inf negative => .inf (!negative)\n  | .nan bits => .nan (F_float64_neg_nan bits)".to_owned(),
            None,
        ));
    }

    Ok(())
}

#[implements("FSpec-FR-812-AC-6")]
#[implements("FSpec-FR-814")]
fn lean_enum_types(input: &Input<'_>, out: &mut Vec<Definition>) -> Lower<()> {
    for id in input.selected_enums {
        let Some(declaration) = input.enums.get(id) else {
            return refuse(
                "model/variant_type",
                "a selected enum type without its checked declaration",
            );
        };
        if declaration.case_nodes.is_empty() {
            return refuse(
                "model/variant_type",
                "a selected enum type without checked case values",
            );
        }
        let constructors = declaration
            .case_nodes
            .keys()
            .map(|case| format!("  | {}", enum_member_name(case)))
            .collect::<Vec<_>>();
        out.push(define(
            declaration.node,
            Some(enum_type_name(id)),
            format!(
                "inductive {} where\n{}\nderiving DecidableEq",
                enum_type_name(id),
                constructors.join("\n")
            ),
            None,
        ));
    }
    out.push(define(
        input.first,
        None,
        "def F_key_lt (a : List Nat) (b : List Nat) : Prop :=\n  match a, b with\n  | [], [] => False\n  | [], _ :: _ => True\n  | _ :: _, [] => False\n  | x :: xs, y :: ys => x < y \\/ (x = y /\\ F_key_lt xs ys)"
            .to_owned(),
        None,
    ));

    Ok(())
}

#[implements("FSpec-FR-812-AC-6")]
#[implements("FSpec-FR-814")]
fn lean_state_types(input: &Input<'_>, out: &mut Vec<Definition>) -> Lower<()> {
    let target = Target::Lean;
    let objects = input.objects;
    for object in objects {
        let record = object.record();
        let fields: Vec<String> = object
            .fields
            .iter()
            .map(|field| {
                let ty = match &field.kind {
                    Kind::Int { .. } => "Int".to_owned(),
                    Kind::Bool => "Bool".to_owned(),
                    Kind::Float64 => "F".to_owned(),
                    Kind::Enum { name, .. } => enum_type_name(name),
                    Kind::ObjectRef { optional, .. } => {
                        if *optional {
                            "Option (List Nat)".to_owned()
                        } else {
                            "List Nat".to_owned()
                        }
                    }
                };
                format!("  {} : {ty}", object.field(field))
            })
            .collect();
        out.push(define(
            object.node,
            Some(record.clone()),
            format!("structure {record} where\n{}", fields.join("\n")),
            None,
        ));
        let pair = format!("List (Prod (List Nat) {record})");
        let defaults: Vec<String> = object
            .fields
            .iter()
            .map(|field| {
                let value = match &field.kind {
                    Kind::Int { .. } => "0".to_owned(),
                    Kind::Bool => "false".to_owned(),
                    Kind::Float64 => "F.finite false 0 (-1074)".to_owned(),
                    Kind::Enum { name, cases, .. } => cases.first().map_or_else(
                        || "".to_owned(),
                        |case| format!("{}.{}", enum_type_name(name), enum_member_name(case)),
                    ),
                    Kind::ObjectRef { optional, .. } => {
                        if *optional {
                            "none".to_owned()
                        } else {
                            "[]".to_owned()
                        }
                    }
                };
                format!("{} := {value}", object.field(field))
            })
            .collect();
        let default = mangle("F_default_", &object.name);
        let get = mangle("F_get_", &object.name);
        let has = mangle("F_has_", &object.name);
        let sorted = mangle("F_sorted_", &object.name);
        let ok = mangle("F_ok_", &object.name);
        out.push(define(
            object.node,
            None,
            format!("def {default} : {record} := {{ {} }}", defaults.join(", ")),
            None,
        ));
        out.push(define(
            object.node,
            None,
            format!(
                "def {get} (k : List Nat) (l : {pair}) : {record} :=\n  match l with\n  | [] => {default}\n  | e :: rest => if e.1 = k then e.2 else {get} k rest"
            ),
            None,
        ));
        out.push(define(
            object.node,
            None,
            format!(
                "def {has} (k : List Nat) (l : {pair}) : Prop :=\n  match l with\n  | [] => False\n  | e :: rest => e.1 = k \\/ {has} k rest"
            ),
            None,
        ));
        out.push(define(
            object.node,
            None,
            format!(
                "def {sorted} (l : {pair}) : Prop :=\n  match l with\n  | [] => True\n  | e :: rest =>\n    match rest with\n    | [] => True\n    | f :: more => F_key_lt e.1 f.1 /\\ {sorted} rest"
            ),
            None,
        ));
        let mut conditions: Vec<String> = object
            .fields
            .iter()
            .flat_map(|field| {
                range_conditions(&format!("e.2.{}", object.field(field)), &field.kind, target)
            })
            .collect();
        for field in &object.fields {
            if let Kind::ObjectRef { optional, .. } = &field.kind {
                let value = format!("e.2.{}", object.field(field));
                let has = mangle("F_has_", &object.name);
                if *optional {
                    conditions.push(format!(
                        "({value} = none \\/ exists parent, {value} = some parent /\\ {has} parent l)"
                    ));
                } else {
                    conditions.push(format!(
                        "exists reference, {value} = reference /\\ {has} reference l"
                    ));
                }
            }
        }
        let each = if conditions.is_empty() {
            "True".to_owned()
        } else {
            conditions.join(" /\\ ")
        };
        out.push(define(
            object.node,
            None,
            format!(
                "def {ok} (l : {pair}) : Prop :=\n  match l with\n  | [] => True\n  | e :: rest => ({each}) /\\ {ok} rest"
            ),
            None,
        ));
    }
    let state_fields: Vec<String> = objects
        .iter()
        .map(|object| {
            format!(
                "  {} : List (Prod (List Nat) {})",
                object.variable(),
                object.record()
            )
        })
        .collect();
    out.push(define(
        input.first,
        None,
        format!("structure State where\n{}", state_fields.join("\n")),
        None,
    ));
    let mut well_typed: Vec<String> = objects
        .iter()
        .flat_map(|object| {
            let v = object.variable();
            [
                format!("{} s.{v}", mangle("F_sorted_", &object.name)),
                format!("{} s.{v}", mangle("F_ok_", &object.name)),
            ]
        })
        .collect();
    for object in objects {
        for bound in input
            .population_bounds
            .iter()
            .filter(|bound| bound.population == object.population)
        {
            let name = mangle("b_", &bound.label);
            out.push(define_at_region(
                object.node,
                name.clone(),
                format!(
                    "def {name} (s : State) : Prop :=\n  s.{}.length <= {}",
                    object.variable(),
                    bound.maximum
                ),
                bound.source_region.clone(),
            ));
            well_typed.push(format!("{name} s"));
        }
    }
    out.push(define(
        input.first,
        None,
        format!(
            "def WF (s : State) : Prop :=\n  {}",
            if well_typed.is_empty() {
                "True".to_owned()
            } else {
                well_typed.join(" /\\\n  ")
            }
        ),
        None,
    ));
    let init = match input.snapshot {
        None => "def Init (s : State) : Prop := WF s".to_owned(),
        Some(snapshot) => {
            let mut parts = Vec::new();
            for object in objects {
                let rows = snapshot_rows(object, snapshot)?;
                let entries: Vec<String> = rows
                    .iter()
                    .map(|(key, values)| {
                        format!(
                            "({}, {})",
                            scalars(key, target),
                            record_literal(object, values, target)
                        )
                    })
                    .collect();
                parts.push(format!(
                    "s.{} = [{}]",
                    object.variable(),
                    entries.join(", ")
                ));
            }
            let body = if parts.is_empty() {
                "True".to_owned()
            } else {
                parts.join(" /\\\n  ")
            };
            format!("def Init (s : State) : Prop :=\n  {body}")
        }
    };
    out.push(define(input.first, None, init, None));
    Ok(())
}

#[implements("FSpec-FR-812-AC-6")]
fn lean_behaviour(input: &Input<'_>, out: &mut Vec<Definition>) -> Lower<()> {
    let target = Target::Lean;
    let objects = input.objects;
    let (clock_types, clock_args) = if let Some(model) = input.dense {
        model.lean_clock_types(input, out);
        (" (c c' : Clocks)", " c c'")
    } else {
        ("", "")
    };
    let mut steps = Vec::new();
    for (index, object) in objects.iter().enumerate() {
        let v = object.variable();
        let has = mangle("F_has_", &object.name);
        let get = mangle("F_get_", &object.name);
        for (at, (operation, lowered)) in object
            .operations
            .iter()
            .zip(&input.operations[index])
            .enumerate()
        {
            let name = object.operation(operation);
            let params = parameters(operation);
            let typed: Vec<String> = params
                .iter()
                .map(|(param, kind)| {
                    let ty = match kind {
                        None => "List Nat".to_owned(),
                        Some(Kind::Bool) => "Bool".to_owned(),
                        Some(Kind::Int { .. }) => "Int".to_owned(),
                        Some(Kind::Float64) => "F".to_owned(),
                        Some(Kind::Enum { name, .. }) => enum_type_name(name),
                        Some(Kind::ObjectRef { optional, .. }) => {
                            if *optional {
                                "Option (List Nat)".to_owned()
                            } else {
                                "List Nat".to_owned()
                            }
                        }
                    };
                    format!("({param} : {ty})")
                })
                .collect();
            let mut lines = vec![format!("{has} r_self s.{v}")];
            for (param, kind) in params.iter().skip(1) {
                if let Some(kind) = kind {
                    lines.extend(range_conditions(param, kind, target));
                }
            }
            lines.extend(input.show.exprs(&lowered.pre)?);
            if let Some(model) = input.dense {
                lines.extend(model.lean_action(input, at)?);
            }
            lines.extend(input.show.exprs(&lowered.post)?);
            lines.push(format!(
                "List.map (fun e => e.1) s'.{v} = List.map (fun e => e.1) s.{v}"
            ));
            for (field, receiver) in frame_fields(object, operation) {
                let f = object.field(field);
                let guard = if receiver { "Not (k = r_self) -> " } else { "" };
                lines.push(format!(
                    "forall k, {has} k s.{v} -> {guard}({get} k s'.{v}).{f} = ({get} k s.{v}).{f}"
                ));
            }
            for other in objects.iter().filter(|other| other.id != object.id) {
                let w = other.variable();
                lines.push(format!("s'.{w} = s.{w}"));
            }
            lines.push("WF s'".to_owned());
            out.push(define(
                lowered.node,
                Some(name.clone()),
                format!(
                    "def {name} (s : State) (s' : State){clock_types} {} : Prop :=\n  {}",
                    typed.join(" "),
                    lines
                        .iter()
                        .map(|line| format!("({line})"))
                        .collect::<Vec<_>>()
                        .join(" /\\\n  ")
                ),
                None,
            ));
            let binders: Vec<String> = params
                .iter()
                .map(|(param, _)| format!("exists {param},"))
                .collect();
            let names: Vec<&str> = params.iter().map(|(param, _)| param.as_str()).collect();
            steps.push(format!(
                "({} {name} s s'{clock_args} {})",
                binders.join(" "),
                names.join(" ")
            ));
        }
    }
    let step = if steps.is_empty() {
        "False".to_owned()
    } else {
        steps.join(" \\/\n  ")
    };
    out.push(define(
        input.first,
        None,
        format!("def Step (s : State) (s' : State){clock_types} : Prop :=\n  {step}"),
        None,
    ));
    if let Some(model) = input.dense {
        model.lean_steps(input, out)?;
    } else {
        out.push(define(
        input.first,
        None,
        "structure Behaviour where\n  st : Nat -> State\n  init : Init (st 0)\n  next : forall n, Step (st n) (st (n + 1)) \\/ (Not (exists t, Step (st n) t) /\\ st (n + 1) = st n)"
            .to_owned(),
        None,
        ));
    }
    for (name, position, object, formula) in input.clauses {
        let Some(object) = objects.get(*object) else {
            continue;
        };
        let clause = mangle("c_", name);
        let holds = mangle("holds_", name);
        let ob = mangle("Ob_", name);
        out.push(define(
            *position,
            Some(clause.clone()),
            format!(
                "def {clause} (s : State) : Prop :=\n  forall r_self, {} r_self s.{} -> {}",
                mangle("F_has_", &object.name),
                object.variable(),
                input.show.expr(*formula)?
            ),
            Some(name),
        ));
        out.push(define(
            *position,
            Some(holds.clone()),
            format!(
                "def {holds} (b : Behaviour) (i : Nat) : Prop :=\n  forall j, i <= j -> {clause} (b.st j)"
            ),
            Some(name),
        ));
        out.push(define(
            *position,
            Some(ob.clone()),
            format!("def {ob} : Prop :=\n  forall b : Behaviour, {holds} b 0"),
            Some(name),
        ));
    }
    temporal::lean(input, out)
}
