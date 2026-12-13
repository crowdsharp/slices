import KellyPortfolioKktDag.Specs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

-- Adapted from the verified CrowdSharp Kelly summit record #125 by albenweeks.

namespace KellyPortfolioKktDag.LogOptimalImpliesNumeraireConditionWitness

private theorem kelly_pos {d : ℕ} (w a : Fin d → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (ha : ∀ j, 0 < a j) :
    0 < ∑ j, w j * a j := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < w j := by
    by_contra! hn
    have h := Finset.sum_nonpos (s := (Finset.univ : Finset (Fin d))) (fun j _ => hn j)
    linarith
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (ha j).le)
    ⟨j,Finset.mem_univ _,mul_pos hj (ha j)⟩

private theorem kelly_right_max {f : ℝ → ℝ} {v : ℝ}
    (hf : HasDerivAt f v 0) (hm : ∀ t ∈ Set.Icc (0:ℝ) 1, f t ≤ f 0) : v ≤ 0 := by
  let s : Set ℝ := Set.Icc 0 1
  have hmax : IsMaxOn f s 0 := hm
  have ht : (1:ℝ) ∈ posTangentConeAt s 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    simp [s, segment_eq_Icc]
  have hh := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos
    hf.hasFDerivAt.hasFDerivWithinAt ht
  simpa using hh

theorem kelly_to_numeraire_ok : KellyPortfolioKktDag.Specs.LogOptimalImpliesNumeraireConditionWitnessSpec := by
  intro S d p R wstar hS hd hp hpSum hR hwstar hwstarSum
  classical
  let A := fun s : Fin S => ∑ k, wstar k * R s k
  have hA (s : Fin S) : 0 < A s := kelly_pos wstar (R s) hwstar hwstarSum (hR s)
  intro hopt j
  let W := fun (t : ℝ) (k : Fin d) => (1-t)*wstar k + t*(if k=j then 1 else 0)
  let f := fun t : ℝ => ∑ s, p s * Real.log (A s + t*(R s j-A s))
  have hW (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      (∀ k, 0 ≤ W t k) ∧ (∑ k, W t k = 1) := by
    constructor
    · intro k
      apply add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hwstar k))
      exact mul_nonneg ht.1 (by split_ifs <;> norm_num)
    · simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum, hwstarSum, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, mul_one]
      ring
  have hform (s : Fin S) (t : ℝ) : (∑ k, W t k * R s k) = A s + t*(R s j-A s) := by
    simp only [W, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, A]
    have he (k : Fin d) : (if k=j then (1:ℝ) else 0)*R s k =
        if k=j then R s j else 0 := by
      by_cases h : k=j <;> simp [h]
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hm (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : f t ≤ f 0 := by
    simpa only [f, hform, zero_mul, add_zero, A] using hopt (W t) (hW t ht).1 (hW t ht).2
  have hderiv : HasDerivAt f (∑ s, p s * ((R s j-A s)/A s)) 0 := by
    apply HasDerivAt.fun_sum
    intro s _
    have ha : HasDerivAt (fun t : ℝ => A s + t*(R s j-A s)) (R s j-A s) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (R s j-A s)).const_add (A s)
    have hn : A s + (0:ℝ)*(R s j-A s) ≠ 0 := by simpa using (hA s).ne'
    simpa [div_eq_mul_inv, mul_comm] using (ha.log hn).const_mul (p s)
  have hn := kelly_right_max hderiv hm
  have he : (∑ s, p s * ((R s j-A s)/A s)) =
      (∑ s, p s * (R s j/A s)) - 1 := by
    simp only [sub_div, div_self (hA _).ne', mul_sub, mul_one, Finset.sum_sub_distrib, hpSum]
  linarith

end KellyPortfolioKktDag.LogOptimalImpliesNumeraireConditionWitness
