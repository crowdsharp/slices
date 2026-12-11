module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b34-markov-vieta-jump-branching-degree/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Distinct Outward Vieta-Involution Neighbors Increasing max(x, y, z) From a Non-Singular Markov Triple (x < y < z) (`For 1 <= x < y < z with x^2 + y^2 + z^2 = 3xyz, exactly C = 2 Vieta flips strictly increase the maximum entry`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (x y z : ℤ), 1 ≤ x → x < y → y < z → x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z → (([3 * y * z - x, 3 * x * z - y, 3 * x * y - z].filter (fun w => z < w)).length : ℝ) = C

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (2) := by
  unfold target_pred
  intro x y z hx hxy hyz h
  have hy : 1 ≤ y := by omega
  have hz : 0 < z := by omega
  have hx1 : 0 ≤ (3*x-1)*z := mul_nonneg (by omega) hz.le
  have hy1 : 0 ≤ (3*y-1)*z := mul_nonneg (by omega) hz.le
  have hL : z < 3*y*z-x := by nlinarith only [hy1,hxy,hyz, show 0 ≤ (3*y-2)*z from mul_nonneg (by omega) hz.le]
  have hR : z < 3*x*z-y := by nlinarith only [hx1,hyz, show 0 ≤ (3*x-2)*z from mul_nonneg (by omega) hz.le]
  have hF : (y-z)*(y+z-3*x*y) = x^2+2*y^2-3*x*y^2 := by nlinarith only [h]
  have hY : x^2 < y^2 := by
    apply pow_lt_pow_left₀ hxy (by omega)
    decide
  have hNeg : (y-z)*(y+z-3*x*y) < 0 := by
    rw [hF]
    nlinarith only [hY, show 0 ≤ (3*x-3)*y^2 from mul_nonneg (by omega) (sq_nonneg y)]
  have hT : ¬ z < 3*x*y-z := by
    intro hbad
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega))) hNeg
  simp only [List.filter_cons, decide_eq_true hL, decide_eq_true hR, decide_eq_false hT,
    Bool.false_eq_true, ite_true, ite_false, List.filter_nil, List.length_cons, List.length_nil]
  try norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
