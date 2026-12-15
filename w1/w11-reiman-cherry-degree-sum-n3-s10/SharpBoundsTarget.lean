import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-reiman-cherry-degree-sum-n3-s10/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-reiman-cherry-degree-sum-n3-s10` — Extremal Graph Theory · Kővári–Sós–Turán Cherry Bounds):
    Reiman–Kővári–Sós–Turán Cherry-Constrained Degree Sum Bound on 3 Vertices (Budget 130/3).
    I. Reiman's (1958) quadratic Cauchy bound ∑ d_j ≤ 13 when ∑ d_j(d_j−1) ≤ 130/3, strictly below linear dominance n + K_cherry + 1 = 142/3. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ d : Fin 3 → ℝ,
    (∀ j : Fin 3, 0 ≤ d j) →
    (∑ j : Fin 3, d j * (d j - 1)) ≤ ((130 : ℝ) / (3 : ℝ)) →
    (∑ j : Fin 3, d j) ≤ C

theorem target_bound : target_pred (13) := by
  refine ⟨by norm_num, ?_⟩
  intro d _ hd
  let total : ℝ := ∑ i : Fin 3, d i
  have hcherry : (∑ i : Fin 3, (d i)^2) - total ≤ (130/3 : ℝ) := by
    simpa only [mul_sub, mul_one, Finset.sum_sub_distrib, pow_two, total] using hd
  have hCauchy : total^2 ≤ (3 : ℝ)*(∑ i : Fin 3, (d i)^2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 => (1 : ℝ)) d
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_ofNat, total] using h
  change total ≤ (13 : ℝ)
  by_contra! h
  have hprod := mul_pos (sub_pos.mpr h) (show 0 < total + 10 by linarith only [h])
  nlinarith only [hCauchy, hcherry, hprod]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
