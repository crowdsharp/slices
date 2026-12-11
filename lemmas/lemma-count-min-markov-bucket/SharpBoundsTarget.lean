import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Universal Hash Bucket Excess Expectation & Markov Tail Lemma (`lemma-count-min-markov-bucket`): Standalone Fubini + Markov inequality over a 2-universal hash family bounding single-row Count-Min overestimation probability. -/
def lemma_count_min_markov_bucket_spec : Prop :=
  ∀ (S : ℕ) (E : Fin S → ℝ) (M : ℝ),
    1 ≤ S → 0 ≤ M →
    (∀ s : Fin S, 0 ≤ E s) →
    (∑ s : Fin S, E s) ≤ (S : ℝ) * M →
    2 * ((Finset.univ.filter (fun s : Fin S => 2 * M < E s)).card) ≤ S

theorem target_lemma : lemma_count_min_markov_bucket_spec := by
  intro S E M hS hM hE hsum
  classical
  let A := Finset.univ.filter (fun i : Fin S => 2*M<E i)
  change 2*A.card ≤ S
  by_cases hA : A.Nonempty
  · have hlt : (∑ i ∈ A, 2*M) < ∑ i ∈ A, E i :=
      Finset.sum_lt_sum_of_nonempty hA (fun i hi => (Finset.mem_filter.mp hi).2)
    have hle : (∑ i ∈ A, E i) ≤ ∑ i : Fin S, E i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hE i)
    simp only [Finset.sum_const,nsmul_eq_mul] at hlt
    by_contra! hbad
    have hc : (S:ℝ) ≤ 2*(A.card:ℝ) := by exact_mod_cast hbad.le
    nlinarith only [hlt,hle,hsum,mul_nonneg (sub_nonneg.mpr hc) hM]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hA]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
