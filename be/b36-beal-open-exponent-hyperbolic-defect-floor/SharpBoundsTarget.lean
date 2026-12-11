import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b36-beal-open-exponent-hyperbolic-defect-floor/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimum Hyperbolic Defect 1 − (1/x + 1/y + 1/z) ≥ C Across Non-Cubic Beal Triples x, y, z ≥ 3 (`min_{x, y, z >= 3, x + y + z >= 10} (1 - (1/x + 1/y + 1/z)) >= C  (1/12 = 0.083333... at (3, 3, 4))`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x y z : ℕ, 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z ∧ 10 ≤ x + y + z → C ≤ (1 : ℝ) - ((1 : ℝ) / (x : ℝ) + 1 / (y : ℝ) + 1 / (z : ℝ))

private theorem invOrder {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : (1:ℝ)/b ≤ 1/a :=
  one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)
private theorem atLeastOneFour (x y z : ℕ)
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (h : 4 ≤ x ∨ 4 ≤ y ∨ 4 ≤ z) : (1:ℝ)/x + 1/y + 1/z ≤ (11:ℝ)/12 := by
  have h₁ := invOrder (by decide : 0 < 3) hx
  have h₂ := invOrder (by decide : 0 < 3) hy
  have h₃ := invOrder (by decide : 0 < 3) hz
  rcases h with h | h | h
  · have h₄ := invOrder (by decide : 0 < 4) h
    norm_num at *
    linarith only [h₄,h₂,h₃]
  · have h₄ := invOrder (by decide : 0 < 4) h
    norm_num at *
    linarith only [h₁,h₄,h₃]
  · have h₄ := invOrder (by decide : 0 < 4) h
    norm_num at *
    linarith only [h₁,h₂,h₄]

theorem target_bound : target_pred (1/12) := by
  intro x y z h
  have hh := atLeastOneFour x y z h.1 h.2.1 h.2.2.1 (by omega)
  linarith only [hh]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
