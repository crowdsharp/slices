import Lean

open Lean

namespace TwinJacobsthal.CheckedProofReplay

private def itemAt (a : Array Json) (i : Nat) : Except String Json :=
  match a[i]? with
  | some found => pure found
  | none => throw s!"Missing entry {i} in the proof certificate."

private def decodeName (j : Json) : Except String Name := do
  (← j.getArr?).foldlM (fun name item => do
    match item with
    | .str s => pure (.str name s)
    | other => pure (.num name (← other.getNat?))) .anonymous

private def decodeNames (j : Json) : Except String (List Name) := do
  return (← (← j.getArr?).mapM decodeName).toList

private partial def decodeLevel (j : Json) : Except String Level := do
  let a ← j.getArr?
  match ← (← itemAt a 0).getNat? with
  | 0 => return .zero
  | 1 => return .succ (← decodeLevel (← itemAt a 1))
  | 2 => return .max (← decodeLevel (← itemAt a 1)) (← decodeLevel (← itemAt a 2))
  | 3 => return .imax (← decodeLevel (← itemAt a 1)) (← decodeLevel (← itemAt a 2))
  | 4 => return .param (← decodeName (← itemAt a 1))
  | _ => throw "Unsupported universe in the proof certificate."

private def decodeBinder (n : Nat) : Except String BinderInfo :=
  match n with
  | 0 => pure .default
  | 1 => pure .implicit
  | 2 => pure .strictImplicit
  | 3 => pure .instImplicit
  | _ => throw "Unsupported binder in the proof certificate."

private def getExpr (table : Array Expr) (j : Json) : Except String Expr := do
  let i ← j.getNat?
  match table[i]? with
  | some found => pure found
  | none => throw s!"Proof certificate refers to missing expression {i}."

private def decodeExpr (table : Array Expr) (j : Json) : Except String Expr := do
  let a ← j.getArr?
  let natural := fun i => (itemAt a i).bind Json.getNat?
  let name := fun i => (itemAt a i).bind decodeName
  let e := fun i => (itemAt a i).bind (getExpr table)
  match ← natural 0 with
  | 0 => return .bvar (← natural 1)
  | 1 => return .sort (← decodeLevel (← itemAt a 1))
  | 2 => return .const (← name 1) (← (← (← itemAt a 2).getArr?).mapM decodeLevel).toList
  | 3 => return .app (← e 1) (← e 2)
  | 4 => return .lam (← name 1) (← e 2) (← e 3) (← decodeBinder (← natural 4))
  | 5 => return .forallE (← name 1) (← e 2) (← e 3) (← decodeBinder (← natural 4))
  | 6 => return .letE (← name 1) (← e 2) (← e 3) (← e 4) (← (← itemAt a 5).getBool?)
  | 7 => return .lit (.natVal (← natural 1))
  | 8 => return .lit (.strVal (← (← itemAt a 1).getStr?))
  | 9 => return .proj (← name 1) (← natural 2) (← e 3)
  | _ => throw "Unsupported expression in the proof certificate."

private def decodeHints (j : Json) : Except String ReducibilityHints := do
  let a ← j.getArr?
  match ← (← itemAt a 0).getNat? with
  | 0 => return .opaque
  | 1 => return .abbrev
  | 2 => return .regular (UInt32.ofNat (← (← itemAt a 1).getNat?))
  | _ => throw "Unsupported reducibility hint in the proof certificate."

private def decodeInductive (table : Array Expr) (j : Json) : Except String InductiveType := do
  let row ← j.getArr?
  let name ← decodeName (← itemAt row 0)
  let type ← getExpr table (← itemAt row 1)
  let ctors ← (← (← itemAt row 2).getArr?).mapM fun j => do
    let row ← j.getArr?
    let name ← decodeName (← itemAt row 0)
    let type ← getExpr table (← itemAt row 1)
    return ({ name, type } : Constructor)
  return { name, type, ctors := ctors.toList }

private def decodeDecl (table : Array Expr) (j : Json) : Except String Declaration := do
  let a ← j.getArr?
  let kind ← (← itemAt a 0).getNat?
  if kind == 3 then
    let levelParams ← decodeNames (← itemAt a 1)
    let numParams ← (← itemAt a 2).getNat?
    let types ← (← (← itemAt a 3).getArr?).mapM (decodeInductive table)
    return .inductDecl levelParams numParams types.toList false
  let name ← decodeName (← itemAt a 1)
  let levelParams ← decodeNames (← itemAt a 2)
  let type ← getExpr table (← itemAt a 3)
  let value ← getExpr table (← itemAt a 4)
  let all ← decodeNames (← itemAt a 5)
  match kind with
  | 0 => return .thmDecl { name, levelParams, type, value, all }
  | 1 =>
    let hints ← decodeHints (← itemAt a 6)
    return .defnDecl { name, levelParams, type, value, all, safety := .safe, hints }
  | 2 => return .opaqueDecl { name, levelParams, type, value, all, isUnsafe := false }
  | _ => throw "Only checked theorems and safe definitions may be restored."

private def decode (data : String) : Except String (Array Declaration) := do
  let a ← (← Json.parse data).getArr?
  let exprs ← (← (← itemAt a 0).getArr?).foldlM (fun table row => do
    return table.push (← decodeExpr table row)) #[]
  (← (← itemAt a 1).getArr?).mapM (decodeDecl exprs)

/-- Reconstruct the embedded terms and submit every declaration to Lean's kernel. -/
def restore (data : String) : CoreM Unit := do
  let declarations ← match decode data with
    | .ok declarations => pure declarations
    | .error failure => throwError failure
  for declaration in declarations do
    Lean.addDecl declaration

/-- Restore elaborator metadata for the direct fields of a recovered structure. -/
def restoreStructure (name ctor : Name) (numParams : Nat)
    (fields : Array (Name × Name)) : CoreM Unit := do
  let descriptions : Array StructureFieldInfo := fields.map fun (fieldName, projFn) =>
    { fieldName, projFn, subobject? := none, binderInfo := .default }
  let mut env := Lean.registerStructure (← getEnv) { structName := name, fields := descriptions }
  for i in [:fields.size] do
    env := Lean.addProjectionFnInfo env fields[i]!.2 ctor numParams i false
  setEnv env
  for (_, projection) in fields do
    if let .defnInfo _ ← getConstInfo projection then
      Lean.setReducibleAttribute projection

end TwinJacobsthal.CheckedProofReplay
