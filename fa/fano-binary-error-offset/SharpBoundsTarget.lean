/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.FanoBinaryErrorOffsetBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : FanoBinaryErrorOffsetBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fa/fano-binary-error-offset/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Fano Converse Binary-Entropy Offset Constant C · ln 2 (`fano-binary-error-offset`):
    Sharp 1-bit additive constant in Fano's linear error-probability converse. -/
def FanoBinaryErrorOffsetBound (C : ℝ) : Prop :=
  ∀ (M : ℕ) (P : Fin M → ℝ) (i₀ : Fin M),
    2 ≤ M → (∀ i : Fin M, 0 < P i) → (∑ i : Fin M, P i = 1) →
    (- ∑ i : Fin M, P i * Real.log (P i)) ≤ C * Real.log 2 + (1 - P i₀) * Real.log ((M : ℝ) - 1)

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

private theorem fiberBound (M : ℕ) (P : Fin M → ℝ) (i₀ : Fin M)
    (hM : 2 ≤ M) (hP : ∀ i, 0 < P i) (hs : ∑ i, P i = 1) :
    (- ∑ i, P i * Real.log (P i)) ≤
      (- P i₀ * Real.log (P i₀) - (1 - P i₀) * Real.log (1 - P i₀)) +
        (1 - P i₀) * Real.log ((M : ℝ) - 1) := by
  let S := (Finset.univ : Finset (Fin M)).erase i₀
  have hp : (∑ i ∈ S, P i) = 1 - P i₀ := by
    have h := Finset.sum_erase_add Finset.univ P (Finset.mem_univ i₀)
    linarith [show (∑ i ∈ S, P i) + P i₀ = 1 from h.trans hs]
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
  linarith

theorem target_bound : FanoBinaryErrorOffsetBound 1 := by
  intro M P i₀ hM hP hs
  have h := fiberBound M P i₀ hM hP hs
  have hb := (Real.binEntropy_le_log_two : Real.binEntropy (P i₀) ≤ Real.log 2)
  simp only [Real.binEntropy, Real.log_inv, mul_neg] at hb
  linarith

theorem coefficient_floor (C : ℝ) (h : FanoBinaryErrorOffsetBound C) : 1 ≤ C := by
  have hh := h 2 (fun _ => (1 / 2 : ℝ)) 0 (by norm_num)
    (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two])
  norm_num [Fin.sum_univ_two] at hh
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at hh
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (le_of_mul_le_mul_right (by linarith only [hh]) hlog)

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
