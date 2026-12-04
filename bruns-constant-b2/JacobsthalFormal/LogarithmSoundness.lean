import JacobsthalFormal.LogarithmRemainder
import Lean

set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators
noncomputable section

theorem oddLogSum_succ (w : ℝ) (k : ℕ) :
    oddLogSum w (k+1) = oddLogSum w k + w^(2*k+1)/(2*k+1) :=
  Finset.sum_range_succ _ _

/- Lean 4.19 eagerly reduces the concrete interval arithmetic while generating
   the recursive equation theorem. Abstract the four interval operations from
   the existing evaluator body, then prove the equations generically. The bridge
   is kernel-checked definitional equality of whole functions; no evaluator or
   theorem statement is changed. addDecl checks the generated safe definition. -/
namespace LogarithmRecurrence419
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let orig ← getConstInfo `JacobsthalLean.NIV.artanhLoop
  let some body := orig.value? | throwError "Expected evaluator definition"
  let mulType := (← getConstInfo `JacobsthalLean.NIV.mul).type
  let divType := (← getConstInfo `JacobsthalLean.NIV.divChecked).type
  let natType := (← getConstInfo `JacobsthalLean.NIV.ofNat).type
  let addType := (← getConstInfo `JacobsthalLean.NIV.add).type
  withLocalDeclD `mul mulType fun mul =>
   withLocalDeclD `divide divType fun divide =>
    withLocalDeclD `natIv natType fun natIv =>
     withLocalDeclD `add addType fun add => do
      let value := body.replace fun e =>
        match e with
        | .const `JacobsthalLean.NIV.mul _ => some mul
        | .const `JacobsthalLean.NIV.divChecked _ => some divide
        | .const `JacobsthalLean.NIV.ofNat _ => some natIv
        | .const `JacobsthalLean.NIV.add _ => some add
        | _ => none
      let value ← mkLambdaFVars #[mul, divide, natIv, add] value
      let type ← inferType value
      addDecl <| .defnDecl {
        name := `JacobsthalFormal.LogarithmRecurrence419.abstractLoop
        levelParams := []
        type := type
        value := value
        hints := .abbrev
        safety := .safe }

theorem original_fun_eq :
    NIV.artanhLoop = abstractLoop NIV.mul NIV.divChecked NIV.ofNat NIV.add := by
  delta NIV.artanhLoop abstractLoop
  rfl

theorem original_eq (w2 pwr ser : NIV) (k fuel : Nat) :
    NIV.artanhLoop w2 k fuel pwr ser =
      abstractLoop NIV.mul NIV.divChecked NIV.ofNat NIV.add w2 k fuel pwr ser :=
  congrFun (congrFun (congrFun (congrFun (congrFun original_fun_eq w2) k) fuel) pwr) ser

theorem abstract_zero_eq (mul : NIV → NIV → NIV) (divide : NIV → NIV → Option NIV)
    (natIv : Nat → NIV) (add : NIV → NIV → NIV)
    (w2 : NIV) (k : Nat) (pwr ser : NIV) :
    abstractLoop mul divide natIv add w2 k 0 pwr ser = some ser := by rfl

theorem abstract_succ_eq (mul : NIV → NIV → NIV) (divide : NIV → NIV → Option NIV)
    (natIv : Nat → NIV) (add : NIV → NIV → NIV)
    (w2 : NIV) (k fuel : Nat) (pwr ser : NIV) :
    abstractLoop mul divide natIv add w2 k (fuel+1) pwr ser =
      (match divide (mul pwr w2) (natIv (2*k+1)) with
       | none => none
       | some term => abstractLoop mul divide natIv add w2 (k+1) fuel (mul pwr w2) (add ser term)) := by rfl

theorem zero_eq (w2 pwr ser : NIV) (k : Nat) : NIV.artanhLoop w2 k 0 pwr ser = some ser := by
  rw [original_eq]
  exact abstract_zero_eq _ _ _ _ _ _ _ _

theorem succ_eq (w2 pwr ser : NIV) (k fuel : Nat) :
    NIV.artanhLoop w2 k (fuel+1) pwr ser =
      (match NIV.divChecked (NIV.mul pwr w2) (NIV.ofNat (2*k+1)) with
       | none => none
       | some term => NIV.artanhLoop w2 (k+1) fuel (NIV.mul pwr w2) (NIV.add ser term)) := by
  simpa only [← original_eq] using
    abstract_succ_eq NIV.mul NIV.divChecked NIV.ofNat NIV.add w2 k fuel pwr ser

end LogarithmRecurrence419

theorem encloses_artanhLoop {w2 pwr ser c : NIV} {w : ℝ} {k : ℕ}
    (hw2 : Encloses w2 (w*w)) (hp : Encloses pwr (w^(2*k+1)))
    (hs : Encloses ser (oddLogSum w (k+1))) (fuel : ℕ)
    (hc : NIV.artanhLoop w2 (k+1) fuel pwr ser = some c) :
    Encloses c (oddLogSum w (k+fuel+1)) := by
  induction fuel generalizing k pwr ser c with
  | zero =>
    have hsc : ser = c := Option.some.inj
      ((LogarithmRecurrence419.zero_eq w2 pwr ser (k+1)).symm.trans hc)
    subst c
    simpa only [Nat.add_zero] using hs
  | succ fuel ih =>
    have hstep := (LogarithmRecurrence419.succ_eq w2 pwr ser (k+1) fuel).symm.trans hc
    have hpnext : Encloses (NIV.mul pwr w2) (w^(2*(k+1)+1)) := by
      have he : w^(2*k+1)*(w*w) = w^(2*(k+1)+1) := by
        rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
        ring
      rw [← he]
      exact encloses_mul hp hw2
    cases ht : NIV.divChecked (NIV.mul pwr w2) (NIV.ofNat (2*(k+1)+1)) with
    | none => simp only [ht, reduceCtorEq] at hstep
    | some term =>
      have hterm := encloses_div hpnext (encloses_ofNat (2*(k+1)+1)) ht
      have hsum : Encloses (NIV.add ser term) (oddLogSum w (k+1+1)) := by
        rw [oddLogSum_succ]
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using encloses_add hs hterm
      have hcnext : NIV.artanhLoop w2 (k+1+1) fuel (NIV.mul pwr w2) (NIV.add ser term) = some c := by
        simpa only [ht] using hstep
      have h := ih hpnext hsum hcnext
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

end
end JacobsthalFormal
