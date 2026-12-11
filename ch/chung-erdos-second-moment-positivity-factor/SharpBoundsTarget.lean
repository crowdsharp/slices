import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ChungErdosSecondMomentPositivityFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ChungErdosSecondMomentPositivityFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/chung-erdos-second-moment-positivity-factor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Chung–Erdős Second-Moment Positivity Constant (Pr[Z > 0] ≥ C · (E[Z])² / E[Z²], C = 1) (`chung-erdos-second-moment-positivity-factor`):
    Exact sharp constant C = 1 in the second-moment positivity inequality Pr[Z > 0] >= C * E[Z]^2 / E[Z^2]. -/
def ChungErdosSecondMomentPositivityFactorBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p Z : Fin n → ℝ),
    1 ≤ n →
    (∀ i : Fin n, 0 ≤ p i ∧ 0 ≤ Z i) →
    (∑ i : Fin n, p i = 1) →
    0 < (∑ i : Fin n, p i * ((Z i) ^ 2)) →
    let μ := ∑ i : Fin n, p i * Z i
    (C * (μ ^ 2)) / (∑ i : Fin n, p i * ((Z i) ^ 2)) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < Z i), p i)

private theorem restricted_cauchy {n : ℕ} (s : Finset (Fin n)) (p Z : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ s, p i * Z i)^2 ≤ (∑ i ∈ s, p i) * ∑ i : Fin n, p i * (Z i)^2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => p i * Z i) (f := p) (g := fun i => p i * (Z i)^2)
    (fun i _ => hp i) (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))
  exact h.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => mul_nonneg (hp i) (sq_nonneg _)))
    (Finset.sum_nonneg (fun i _ => hp i)))

private theorem positive_support_cauchy {n : ℕ} (p Z : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ 0 ≤ Z i) :
    (∑ i : Fin n, p i * Z i)^2 ≤
      (∑ i ∈ Finset.univ.filter (fun i => 0 < Z i), p i) * ∑ i : Fin n, p i * (Z i)^2 := by
  let s := Finset.univ.filter (fun i => 0 < Z i)
  have he : (∑ i ∈ s, p i * Z i) = ∑ i : Fin n, p i * Z i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ his
    have hz : Z i = 0 := le_antisymm (le_of_not_gt (fun hi => his (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))) (hp i).2
    rw [hz, mul_zero]
  rw [← he]
  exact restricted_cauchy s p Z (fun i => (hp i).1)

theorem target_bound : ChungErdosSecondMomentPositivityFactorBound (1) := by
  intro n p Z _ hp _ hm μ
  rw [one_mul, div_le_iff₀ hm]
  exact positive_support_cauchy p Z hp

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
