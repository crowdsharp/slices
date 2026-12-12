import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Basic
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

/-- Busy Beaver `BB(3) = 21` benchmark: `∀ s : ℕ, s = 21 → C ≤ s` (`C = 21`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ (δ : Fin 3 → Bool → Bool × Bool × Option (Fin 3)) (s : ℕ), 1 ≤ s ∧ C ≤ (s : ℝ) ∧ ((tmStep3 δ)^[s - 1] (some (0 : Fin 3), 0, fun _ => false)).1 ≠ none ∧ ((tmStep3 δ)^[s] (some (0 : Fin 3), 0, fun _ => false)).1 = none

end SharpBounds

namespace SharpBounds

private def champion (q : Fin 3) (v : Bool) : Bool × Bool × Option (Fin 3) :=
  match q.val, v with
  | 0, false => (true, true, some (1:Fin 3))
  | 0, true => (true, true, none)
  | 1, false => (true, false, some (1:Fin 3))
  | 1, true => (false, true, some (2:Fin 3))
  | 2, false => (true, false, some (2:Fin 3))
  | 2, true => (true, false, some (0:Fin 3))
  | _, _ => (false, false, none)

set_option maxRecDepth 4096 in
theorem target_bound : target_pred (21 : ℝ) := by
  exact ⟨champion,21,by norm_num,le_rfl,by decide +kernel,by decide +kernel⟩

end SharpBounds

#print axioms SharpBounds.target_bound
