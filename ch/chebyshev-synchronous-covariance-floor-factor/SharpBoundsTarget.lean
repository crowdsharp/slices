/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ch/chebyshev-synchronous-covariance-floor-factor/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Sharp Chebyshev Synchronous Mean-Product Factor (E[AB] ≥ C · E[A] E[B], Exact C = 1) (`chebyshev-synchronous-covariance-floor-factor`):
    Sharp universal factor C = 1 in Chebyshev's monotone sum inequality. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ 1 ∧
  ∀ {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℝ),
    (∀ i, 0 ≤ a i ∧ 0 ≤ b i) →
    Monotone a → Monotone b →
    C * ((∑ i : Fin n, a i) * (∑ j : Fin n, b j)) ≤ (n : ℝ) * (∑ i : Fin n, a i * b i)

private theorem korkine {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, (a i - a j) * (b i - b j)) =
      2 * (n : ℝ) * (∑ i : Fin n, a i * b i) - 2 * (∑ i : Fin n,a i) * (∑ j : Fin n,b j) := by
  have hrow (i : Fin n) :
      (∑ j, (a i - a j) * (b i - b j)) =
        (n : ℝ) * (a i * b i) - a i * (∑ j, b j) -
          (∑ j, a j) * b i + ∑ j, a j * b j := by
    calc
      _ = ∑ j : Fin n, (a i * b i - a i * b j - a j * b i + a j * b j) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
          Finset.sum_mul, nsmul_eq_mul]
  simp_rw [hrow]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem synchronous_bound {n : ℕ} (a b : Fin n → ℝ)
    (hs : ∀ i j, 0 ≤ (a i - a j) * (b i - b j)) :
    (∑ i, a i) * (∑ i, b i) ≤ (n : ℝ) * (∑ i, a i * b i) := by
  have h : 0 ≤ ∑ i, ∑ j, (a i - a j) * (b i - b j) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hs i j))
  rw [korkine] at h
  linarith

theorem target_bound : target_prop (1 : ℝ) := by
  refine ⟨le_rfl, ?_⟩
  intro n hn a b hpos ha hb
  rw [one_mul]
  apply synchronous_bound
  intro i j
  rcases le_total i j with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha h)) (sub_nonpos.mpr (hb h))
  · exact mul_nonneg (sub_nonneg.mpr (ha h)) (sub_nonneg.mpr (hb h))

#print axioms target_bound

end SharpBounds
