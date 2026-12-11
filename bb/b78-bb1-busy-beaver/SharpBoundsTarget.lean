import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Deterministic 1-state binary Turing machine step (symbol, moveRight, nextState). -/
def tmStep1 (δ : Fin 1 → Bool → Bool × Bool × Option (Fin 1))
    (cfg : Option (Fin 1) × ℤ × (ℤ → Bool)) : Option (Fin 1) × ℤ × (ℤ → Bool) :=
  match cfg.1 with
  | none => cfg
  | some q =>
    let head := cfg.2.1
    let tape := cfg.2.2
    let (w, dir, q') := δ q (tape head)
    let tape' : ℤ → Bool := fun i => if i = head then w else tape i
    let head' : ℤ := if dir then head + 1 else head - 1
    (q', head', tape')

/-- Busy Beaver `BB(1) = 1 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ (δ : Fin 1 → Bool → Bool × Bool × Option (Fin 1)) (s : ℕ), 1 ≤ s ∧ C ≤ (s : ℝ) ∧ ((tmStep1 δ)^[s - 1] (some (0 : Fin 1), 0, fun _ => false)).1 ≠ none ∧ ((tmStep1 δ)^[s] (some (0 : Fin 1), 0, fun _ => false)).1 = none ∧ ∃ pos : ℤ, ((tmStep1 δ)^[s] (some (0 : Fin 1), 0, fun _ => false)).2.2 pos = true

end SharpBounds

namespace SharpBounds

private def champion (q : Fin 1) (b : Bool) : Bool × Bool × Option (Fin 1) :=
  match q.val, b with
  | 0, false => (true, true, none)
  | 0, true => (false, true, none)
  | _, _ => (false, false, none)

set_option maxRecDepth 10000 in
theorem target_bound : target_pred (1 : ℝ) := by
  refine ⟨champion, 1, by norm_num, by norm_num, ?_, ?_, ⟨0, ?_⟩⟩
  · decide +kernel
  · rfl
  · rfl

end SharpBounds

#print axioms SharpBounds.target_bound
