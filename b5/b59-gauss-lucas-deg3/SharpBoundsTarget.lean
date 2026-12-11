module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b59-gauss-lucas-deg3/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Gauss–Lucas Theorem (degree 3):
    every critical point `w` of `(z - r1)(z - r2)(z - r3)` satisfies `‖w‖ ≤ C · max(‖r1‖, ‖r2‖, ‖r3‖)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r1 r2 r3 w : ℂ,
    3 * w ^ 2 - 2 * (r1 + r2 + r3) * w + (r1 * r2 + r2 * r3 + r3 * r1) = 0 →
    ‖w‖ ≤ C * max ‖r1‖ (max ‖r2‖ ‖r3‖)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro r1 r2 r3 w h
  let P : Polynomial ℂ := (Polynomial.X - Polynomial.C r1) *
    (Polynomial.X - Polynomial.C r2) * (Polynomial.X - Polynomial.C r3)
  let R := max ‖r1‖ (max ‖r2‖ ‖r3‖)
  have h1 := Polynomial.X_sub_C_ne_zero r1
  have h2 := Polynomial.X_sub_C_ne_zero r2
  have h3 := Polynomial.X_sub_C_ne_zero r3
  have hd : P.natDegree = 3 := by
    simp only [P, Polynomial.natDegree_mul (mul_ne_zero h1 h2) h3,
      Polynomial.natDegree_mul h1 h2, Polynomial.natDegree_X_sub_C]
  have hd0 : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hd]; decide)
  have hdne : P.derivative ≠ 0 := by
    intro he
    have h0 := Polynomial.derivative_eq_zero.mp he
    omega
  have hEval : P.derivative.eval w = 0 := by
    simp only [P, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, mul_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination h
  have hmem : w ∈ P.derivative.rootSet ℂ := Polynomial.mem_rootSet.mpr
    ⟨hdne, by simpa only [Polynomial.coe_aeval_eq_eval] using hEval⟩
  have hsubset : P.rootSet ℂ ⊆ Metric.closedBall 0 R := by
    intro y hy
    have hroot := (Polynomial.mem_rootSet.mp hy).2
    simp only [Polynomial.coe_aeval_eq_eval, P, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hroot
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hroot with (rfl | rfl) | rfl
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hm := Polynomial.rootSet_derivative_subset_convexHull_rootSet hd0 hmem
  have hb := convexHull_min hsubset (convex_closedBall (0 : ℂ) R) hm
  simpa only [Metric.mem_closedBall, dist_zero_right, R, one_mul] using hb

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
