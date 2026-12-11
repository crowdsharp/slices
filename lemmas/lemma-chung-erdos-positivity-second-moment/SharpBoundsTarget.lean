import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_chung_erdos_positivity_second_moment/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Chung–Erdős / θ = 0 Paley–Zygmund Positivity Lemma (Pr[Z > 0] · E[Z²] ≥ (E[Z])²) (`lemma-chung-erdos-positivity-second-moment`): Restricting ∑ p_i Z_i to the support A = {i : Z_i > 0} and applying weighted Cauchy–Schwarz (∑_{i∈A} √p_i · √p_i Z_i)² ≤ (∑_{i∈A} p_i)(∑_{i∈A} p_i Z_i²) proves Pr[Z > 0] ≥ (E[Z])² / E[Z²] without even needing ∑ p_i = 1! -/
def lemma_chung_erdos_positivity_second_moment_spec : Prop :=
  ∀ (n : ℕ) (p Z : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ p i ∧ 0 ≤ Z i) →
    ((∑ i : Fin n, p i * Z i) ^ 2) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < Z i), p i) *
      (∑ i : Fin n, p i * ((Z i) ^ 2))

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

theorem target_lemma : lemma_chung_erdos_positivity_second_moment_spec := by
  intro n p Z hp
  exact positive_support_cauchy p Z hp

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
