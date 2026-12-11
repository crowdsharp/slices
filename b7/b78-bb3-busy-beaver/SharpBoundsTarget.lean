/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bb/b78-bb3-busy-beaver/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Deterministic 3-state binary Turing machine step (symbol, moveRight, nextState). -/
def tmStep3 (δ : Fin 3 → Bool → Bool × Bool × Option (Fin 3))
    (cfg : Option (Fin 3) × ℤ × (ℤ → Bool)) : Option (Fin 3) × ℤ × (ℤ → Bool) :=
  match cfg.1 with
  | none => cfg
  | some q =>
    let head := cfg.2.1
    let tape := cfg.2.2
    let (w, dir, q') := δ q (tape head)
    let tape' : ℤ → Bool := fun i => if i = head then w else tape i
    let head' : ℤ := if dir then head + 1 else head - 1
    (q', head', tape')

/-- Busy Beaver `BB(3) = 21 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ (δ : Fin 3 → Bool → Bool × Bool × Option (Fin 3)) (s : ℕ), 1 ≤ s ∧ C ≤ (s : ℝ) ∧ ((tmStep3 δ)^[s - 1] (some (0 : Fin 3), 0, fun _ => false)).1 ≠ none ∧ ((tmStep3 δ)^[s] (some (0 : Fin 3), 0, fun _ => false)).1 = none ∧ ∃ pos : ℤ, ((tmStep3 δ)^[s] (some (0 : Fin 3), 0, fun _ => false)).2.2 pos = true

private def machine (q : Fin 3) (bit : Bool) : Bool × Bool × Option (Fin 3) :=
  if q = 0 then (if bit then (true, true, none) else (true, true, some 1)) else
  if q = 1 then (if bit then (false, true, some 2) else (true, false, some 1)) else
  (if bit then (true, false, some 0) else (true, false, some 2))

private def blank : Option (Fin 3) × ℤ × (ℤ → Bool) := (some 0, 0, fun _ => false)

private theorem before_halt : ((tmStep3 machine)^[20] blank).1 ≠ none := by
  decide +kernel

private theorem halts : ((tmStep3 machine)^[21] blank).1 = none := by
  decide +kernel

private theorem writes : ((tmStep3 machine)^[21] blank).2.2 0 = true := by
  decide +kernel

theorem target_bound : target_pred 21 := by
  exact ⟨machine, 21, by norm_num, le_rfl, before_halt, halts, 0, writes⟩

#print axioms target_bound

end SharpBounds
