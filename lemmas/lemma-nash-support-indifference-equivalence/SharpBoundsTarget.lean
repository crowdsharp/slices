import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_nash_support_indifference_equivalence/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Nash Support-Indifference Characterization (pᵀ u = max_i u_i ⇔ ∀ i, p_i > 0 ⇒ u_i = max_r u_r) (`lemma-nash-support-indifference-equivalence`): A probability distribution p ∈ Δ_m achieves optimal expected payoff iff every action in its positive support {i : p_i > 0} is a pure best response. -/
def lemma_nash_support_indifference_equivalence_spec : Prop :=
  ∀ (m : ℕ) (p u : Fin m → ℝ),
    1 ≤ m → (∀ i : Fin m, 0 ≤ p i) → (∑ i : Fin m, p i = 1) →
    ((∀ r : Fin m, u r ≤ ∑ i : Fin m, p i * u i) ↔
     (∀ i : Fin m, 0 < p i → ∀ r : Fin m, u r ≤ u i))

theorem target_lemma : lemma_nash_support_indifference_equivalence_spec := by
  intro m p u _ hp hone
  let v := ∑ i : Fin m, p i * u i
  change (∀ r, u r ≤ v) ↔ _
  constructor
  · intro h i hi r
    have hnonneg (j) : 0 ≤ p j * (v - u j) := mul_nonneg (hp j) (sub_nonneg.mpr (h j))
    have hsum : (∑ j : Fin m, p j * (v - u j)) = 0 := by
      rw [Finset.sum_congr rfl (fun j _ => mul_sub (p j) v (u j)), Finset.sum_sub_distrib,
        ← Finset.sum_mul, hone, one_mul]
      exact sub_self v
    have hterm := Finset.single_le_sum (f := fun j => p j * (v - u j))
      (fun j _ => hnonneg j) (Finset.mem_univ i)
    rw [hsum] at hterm
    have hvi : v ≤ u i := by
      by_contra! hc
      exact (not_lt_of_ge hterm) (mul_pos hi (sub_pos.mpr hc))
    exact (h r).trans hvi
  · intro h r
    calc
      u r = ∑ i : Fin m, p i * u r := by rw [← Finset.sum_mul, hone, one_mul]
      _ ≤ v := by
        apply Finset.sum_le_sum
        intro i _
        rcases (hp i).eq_or_lt with hz | hi
        · rw [← hz, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (h i hi r) (hp i)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
