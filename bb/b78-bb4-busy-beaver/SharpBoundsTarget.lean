import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Deterministic 4-state binary Turing machine step (symbol, moveRight, nextState). -/
def tmStep4 (δ : Fin 4 → Bool → Bool × Bool × Option (Fin 4))
    (cfg : Option (Fin 4) × ℤ × (ℤ → Bool)) : Option (Fin 4) × ℤ × (ℤ → Bool) :=
  match cfg.1 with
  | none => cfg
  | some q =>
    let head := cfg.2.1
    let tape := cfg.2.2
    let (w, dir, q') := δ q (tape head)
    let tape' : ℤ → Bool := fun i => if i = head then w else tape i
    let head' : ℤ := if dir then head + 1 else head - 1
    (q', head', tape')

/-- Busy Beaver `BB(4) = 107 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ (δ : Fin 4 → Bool → Bool × Bool × Option (Fin 4)) (s : ℕ), 1 ≤ s ∧ C ≤ (s : ℝ) ∧ ((tmStep4 δ)^[s - 1] (some (0 : Fin 4), 0, fun _ => false)).1 ≠ none ∧ ((tmStep4 δ)^[s] (some (0 : Fin 4), 0, fun _ => false)).1 = none ∧ ∃ pos : ℤ, ((tmStep4 δ)^[s] (some (0 : Fin 4), 0, fun _ => false)).2.2 pos = true

end SharpBounds

namespace SharpBounds

private def champion (q : Fin 4) (b : Bool) : Bool × Bool × Option (Fin 4) :=
  match q.val, b with
  | 0, false => (true, true, some 1)
  | 0, true => (true, false, some 1)
  | 1, false => (true, false, some 0)
  | 1, true => (false, false, some 2)
  | 2, false => (true, true, none)
  | 2, true => (true, false, some 3)
  | 3, false => (true, true, some 3)
  | 3, true => (false, true, some 0)
  | _, _ => (false, false, none)

set_option maxRecDepth 10000 in
theorem target_bound : target_pred (107 : ℝ) := by
  refine ⟨champion, 107, by norm_num, by norm_num, ?_, ?_, ⟨-10, ?_⟩⟩
  · decide +kernel
  · rfl
  · rfl

end SharpBounds

#print axioms SharpBounds.target_bound
