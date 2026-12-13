import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

namespace Chebyshev349

theorem identity349 (n : ℕ) (a b : Fin n → ℝ) :
    2 * ((n : ℝ) * (∑ i : Fin n, a i * b i) - (∑ i : Fin n, a i) * (∑ i : Fin n, b i)) =
      ∑ i : Fin n, ∑ j : Fin n, (a i-a j)*(b i-b j) := by
  have h (i : Fin n) :
      (∑ j : Fin n, (a i - a j)*(b i-b j)) =
      (n : ℝ)*(a i*b i) - a i*(∑ j : Fin n, b j) -
        (∑ j : Fin n, a j)*b i + ∑ j : Fin n, a j*b j := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Chebyshev349

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ch/b59-chebyshev-sum-ineq/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Chebyshev's Monotone Sum Inequality:
    for monotone `a, b : Fin n → ℝ`, `C · (∑ a)(∑ b) ≤ n · ∑ a_i b_i` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ), Monotone a → Monotone b →
    C * (∑ i : Fin n, a i) * (∑ i : Fin n, b i) ≤ (n : ℝ) * ∑ i : Fin n, a i * b i

theorem target_bound : target_pred (1) := by
  intro n a b ha hb
  have hs : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i-a j)*(b i-b j) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rcases le_total i j with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha h)) (sub_nonpos.mpr (hb h))
    · exact mul_nonneg (sub_nonneg.mpr (ha h)) (sub_nonneg.mpr (hb h))
  rw [← Chebyshev349.identity349 n a b] at hs
  rw [one_mul]
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
