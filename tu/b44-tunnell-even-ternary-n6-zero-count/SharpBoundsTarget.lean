import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under tu/b44-tunnell-even-ternary-n6-zero-count/ (exclude .lake/) -/


namespace SharpBounds

/-- Tunnell's Even Ternary Form Representation Count #{(x,y,z) ∈ ℤ³ : 4x² + y² + 8z² = 3} ≤ C (Certifying n = 6) (`|{(x,y,z) in Z^3 : 4*x^2 + y^2 + 8*z^2 = 3}| <= C  (2 -> sharp 0)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc (-3 : ℤ) 3 ×ˢ (Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3)).filter (fun xyz => 4 * xyz.1 ^ 2 + xyz.2.1 ^ 2 + 8 * xyz.2.2 ^ 2 = 3)).card : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (0) := by
  have impossible (x y z : ℤ) (hx : x ∈ Finset.Icc (-3 : ℤ) 3)
      (hy : y ∈ Finset.Icc (-3 : ℤ) 3) :
      4 * x ^ 2 + y ^ 2 + 8 * z ^ 2 ≠ 3 := by
    simp only [Finset.mem_Icc] at hx hy
    obtain ⟨_, _⟩ := hx
    obtain ⟨_, _⟩ := hy
    intro h
    generalize z ^ 2 = k at h
    interval_cases x <;> interval_cases y <;> norm_num at h <;> omega
  unfold target_pred
  rw [Nat.cast_nonpos, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y, z⟩ hmem
  have ⟨hx, hyz⟩ := Finset.mem_product.mp hmem
  exact impossible x y z hx (Finset.mem_product.mp hyz).1

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
