import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-doeblin-tv-contraction-n17-eps-1-188/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-doeblin-tv-contraction-n17-eps-1-188` — Markov Chains · Doeblin Ergodic Contraction):
    Doeblin 17-State Markov TV Contraction Constant at Entrywise Floor ε = 1/188.
    W. Doeblin's (1937) exact L¹ contraction coefficient 1 − 17ε = 171/188 for 17-state stochastic kernels with P_{ij} ≥ 1/188, improving single-column coupling 1 − ε = 187/188. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (P : Fin 17 → Fin 17 → ℝ) (u v : Fin 17 → ℝ),
    (∀ i j : Fin 17, ((1 : ℝ) / (188 : ℝ)) ≤ P i j) →
    (∀ i : Fin 17, (∑ j : Fin 17, P i j) = 1) →
    (∑ i : Fin 17, u i) = (∑ i : Fin 17, v i) →
    (∑ j : Fin 17, |∑ i : Fin 17, (u i - v i) * P i j|) ≤ C * (∑ i : Fin 17, |u i - v i|)

theorem target_bound : target_pred (171/188) := by
  refine ⟨by norm_num, ?_⟩
  intro P u v hf hs hm
  let Q (i j : Fin 17) := P i j - (1/188 : ℝ)
  have hn (i j : Fin 17) : 0 ≤ Q i j := sub_nonneg.mpr (hf i j)
  have hrow (i : Fin 17) : (∑ j : Fin 17, Q i j) = (171/188 : ℝ) := by
    simp only [Q, Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hcancel (j : Fin 17) : (∑ i : Fin 17, (u i-v i)*P i j) =
      ∑ i : Fin 17, (u i-v i)*Q i j := by
    simp only [Q, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm, sub_self, zero_mul, sub_zero]
  calc
    _ = ∑ j : Fin 17, |∑ i : Fin 17, (u i-v i)*Q i j| := by simp only [hcancel]
    _ ≤ ∑ j : Fin 17, ∑ i : Fin 17, |(u i-v i)*Q i j| :=
      Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ = _ := by
      simp_rw [abs_mul, abs_of_nonneg (hn _ _)]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hrow, ← Finset.sum_mul, mul_comm]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
