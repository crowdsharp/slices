/- Adapted from CrowdSharp verified lemma record #4989, albenweeks. -/
import FanoDataProcessingDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace FanoDataProcessingDag.FanoEntropyErrorConverseWitness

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
    linarith only [h]
  have h := Finset.sum_le_sum (fun i hi => hlocal i hi)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum S (fun i => b i) c, hscale] at h
  simpa [c] using h

private theorem fiberBound (M : ℕ) (P : Fin M → ℝ) (i₀ : Fin M)
    (hM : 2 ≤ M) (hP : ∀ i, 0 < P i) (hs : ∑ i, P i = 1) :
    (- ∑ i, P i * Real.log (P i)) ≤
      (- P i₀ * Real.log (P i₀) - (1 - P i₀) * Real.log (1 - P i₀)) +
        (1 - P i₀) * Real.log ((M : ℝ) - 1) := by
  let S := (Finset.univ : Finset (Fin M)).erase i₀
  have hp : (∑ i ∈ S, P i) = 1 - P i₀ :=
    eq_sub_of_add_eq ((Finset.sum_erase_add Finset.univ P (Finset.mem_univ i₀)).trans hs)
  have hcard : S.card = M - 1 := by simp [S]
  have hne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  have hc : (∑ _i ∈ S, (1 : ℝ)) = (M : ℝ) - 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    exact Nat.cast_sub (by omega)
  have h₀ : 0 < 1 - P i₀ := by
    rw [← hp]
    exact Finset.sum_pos (fun i _ => hP i) hne
  have h₁ : 0 < (M : ℝ) - 1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < M by omega))
  have h := logSum S hne P (fun _ => 1) (fun i _ => hP i) (fun _ _ => zero_lt_one)
  simp only [div_one] at h
  rw [hp, hc, Real.log_div h₀.ne' h₁.ne', mul_sub] at h
  have ht := Finset.sum_erase_add Finset.univ (fun i => P i * Real.log (P i)) (Finset.mem_univ i₀)
  change (∑ i ∈ S, P i * Real.log (P i)) + P i₀ * Real.log (P i₀) = _ at ht
  linarith only [h, ht]

theorem fano_entropy_converse_ok : Specs.FanoEntropyErrorConverseWitnessSpec := by
  intro M P i₀ hM hP hs
  have he : 1 - (1 - P i₀) = P i₀ := by ring
  dsimp
  rw [he]
  exact fiberBound M P i₀ hM hP hs

end FanoDataProcessingDag.FanoEntropyErrorConverseWitness

#print axioms FanoDataProcessingDag.FanoEntropyErrorConverseWitness.fano_entropy_converse_ok
