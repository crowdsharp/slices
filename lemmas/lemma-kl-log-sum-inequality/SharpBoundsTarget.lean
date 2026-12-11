/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_kl_log_sum_inequality/ -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Information-Theoretic Log-Sum Inequality ∑ a_i ln(a_i / b_i) ≥ A ln(A / B) (`lemma-kl-log-sum-inequality`): Standalone log-sum inequality driving KL convexity, nonnegativity of relative entropy, and Markov data-processing. -/
def lemma_kl_log_sum_inequality_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    1 ≤ n →
    (∀ i : Fin n, 0 < a i ∧ 0 < b i) →
    (∑ i : Fin n, a i) * Real.log ((∑ i : Fin n, a i) / (∑ i : Fin n, b i)) ≤
      ∑ i : Fin n, a i * Real.log (a i / b i)

private theorem logSum {ι : Type*} (S : Finset ι) (hne : S.Nonempty) (a b : ι → ℝ)
    (ha : ∀ i ∈ S, 0 < a i) (hb : ∀ i ∈ S, 0 < b i) :
    (∑ i ∈ S, a i) * Real.log ((∑ i ∈ S, a i) / (∑ i ∈ S, b i)) ≤
      ∑ i ∈ S, a i * Real.log (a i / b i) := by
  have hA := Finset.sum_pos ha hne
  have hB := Finset.sum_pos hb hne
  let c := (∑ i ∈ S, a i) / (∑ i ∈ S, b i)
  have hc : 0 < c := div_pos hA hB
  have hscale : c * (∑ i ∈ S, b i) = ∑ i ∈ S, a i := div_mul_cancel₀ _ hB.ne'
  have hlocal (i : ι) (hi : i ∈ S) :
      a i * Real.log c ≤ a i * Real.log (a i / b i) + c * b i - a i := by
    have hi' := div_pos (ha i hi) (hb i hi)
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hc hi')) (ha i hi).le
    rw [Real.log_div hc.ne' hi'.ne', mul_sub, mul_sub, mul_one] at h
    have heq : a i * (c / (a i / b i)) = c * b i := by
      field_simp [(ha i hi).ne', (hb i hi).ne']
    rw [heq] at h
    linarith
  have h := Finset.sum_le_sum (fun i hi => hlocal i hi)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum S (fun i => b i) c, hscale] at h
  simpa [c] using h

theorem target_lemma : lemma_kl_log_sum_inequality_spec := by
  intro n a b hn hab
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact logSum Finset.univ hne a b (fun i _ => (hab i).1) (fun i _ => (hab i).2)

#print axioms target_lemma

end CrowdSharp.Lemmas
