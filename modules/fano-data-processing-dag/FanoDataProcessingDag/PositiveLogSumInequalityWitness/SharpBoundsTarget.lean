/- Adapted from CrowdSharp verified lemma record #5525, albenweeks. -/
import FanoDataProcessingDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped Classical

namespace FanoDataProcessingDag.PositiveLogSumInequalityWitness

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

theorem pos_log_sum_ineq_ok : Specs.PositiveLogSumInequalityWitnessSpec := by
  intro n a b hn hab
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact logSum Finset.univ hne a b (fun i _ => (hab i).1) (fun i _ => (hab i).2)

end FanoDataProcessingDag.PositiveLogSumInequalityWitness

#print axioms FanoDataProcessingDag.PositiveLogSumInequalityWitness.pos_log_sum_ineq_ok
