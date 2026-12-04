import Subcubic.EulerPrimeTailBounds
import Mathlib.Tactic.NormNum.Prime

/-! Convergence and strict exponential bounds for the actual infinite
prime tails. Finite product bounds are also exposed for later assembly. -/
namespace Subcubic
open scoped BigOperators

theorem finite_prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, (1+f i)) ≤ Real.exp (∑ i ∈ s, f i) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i hi
    linarith [hf i hi]
  · intro i hi
    simpa only [add_comm] using Real.add_one_le_exp (f i)

theorem infinite_prod_one_add_lt_exp {ι : Type*} {f : ι → ℝ} {C : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hpos : ∃ i, 0 < f i)
    (hbound : ∀ s : Finset ι, (∑ i ∈ s, f i) ≤ C) :
    Multipliable (fun i => 1+f i) ∧ (∏' i, (1+f i)) < Real.exp C := by
  have hpositive : ∀ i, 0 < 1+f i := fun i => by linarith [hf i]
  have hlog0 : ∀ i, 0 ≤ Real.log (1+f i) := fun i => Real.log_nonneg (by linarith [hf i])
  have hlogle : ∀ i, Real.log (1+f i) ≤ f i := fun i => by
    have h := Real.log_le_sub_one_of_pos (hpositive i)
    linarith
  have hfs : Summable f := summable_of_sum_le hf hbound
  have hls : Summable (fun i => Real.log (1+f i)) :=
    summable_of_sum_le hlog0 (fun s =>
      (Finset.sum_le_sum (fun i _ => hlogle i)).trans (hbound s))
  have hp := hls.hasSum.rexp
  have he : (Real.exp ∘ fun i => Real.log (1+f i)) = (fun i => 1+f i) := by
    funext i
    exact Real.exp_log (hpositive i)
  rw [he] at hp
  refine ⟨hp.multipliable,?_⟩
  rw [hp.tprod_eq]
  obtain ⟨i,hi⟩ := hpos
  have histrict : Real.log (1+f i) < f i := by
    have h := Real.log_lt_sub_one_of_pos (hpositive i) (by linarith : 1+f i ≠ 1)
    linarith
  have hlt := tsum_lt_tsum hlogle histrict hls hfs
  exact Real.exp_lt_exp.mpr (hlt.trans_le (tsum_le_of_sum_le hfs hbound))

theorem eulerPrimeOne_finite_product_le (s : Finset ℕ)
    (hs : ∀ p ∈ s, Odd p ∧ 3722 < p) :
    (∏ p ∈ s, (1+eulerPrimeOneTerm p)) ≤ Real.exp (1/3721) := by
  have h := finite_prod_one_add_le_exp_sum s eulerPrimeOneTerm (by
    intro p hp
    have hlarge : (3722:ℝ) < p := by exact_mod_cast (hs p hp).2
    have hsub : (0:ℝ) ≤ (p:ℝ)-1 := by linarith
    unfold eulerPrimeOneTerm
    positivity)
  exact h.trans (Real.exp_le_exp.mpr (eulerPrimeOne_finite_sum_le s hs))

theorem eulerPrimeSqrt_finite_product_le (s : Finset ℕ)
    (hs : ∀ p ∈ s, Odd p ∧ 3722 < p) :
    (∏ p ∈ s, (1+eulerPrimeSqrtTerm p)) ≤ Real.exp (2/61) := by
  have h := finite_prod_one_add_le_exp_sum s eulerPrimeSqrtTerm (by
    intro p hp
    have hlarge : (3722:ℝ) < p := by exact_mod_cast (hs p hp).2
    have hsub : (0:ℝ) ≤ (p:ℝ)-1 := by linarith
    unfold eulerPrimeSqrtTerm
    positivity)
  exact h.trans (Real.exp_le_exp.mpr (eulerPrimeSqrt_finite_sum_le s hs))

theorem eulerPrimeOne_infinite_tail :
    Multipliable (fun p : EulerTailPrime => 1+eulerPrimeOneTerm p.val) ∧
      (∏' p : EulerTailPrime, (1+eulerPrimeOneTerm p.val)) < Real.exp (1/3721) := by
  apply infinite_prod_one_add_lt_exp
  · intro p
    have hlarge : (3722:ℝ) < p.val := by exact_mod_cast p.property.2
    have hsub : (0:ℝ) ≤ (p.val:ℝ)-1 := by linarith
    unfold eulerPrimeOneTerm
    positivity
  · refine ⟨⟨3733,by norm_num,by norm_num⟩,?_⟩
    norm_num [eulerPrimeOneTerm]
  · exact eulerPrimeOne_subtype_sum_le

theorem eulerPrimeSqrt_infinite_tail :
    Multipliable (fun p : EulerTailPrime => 1+eulerPrimeSqrtTerm p.val) ∧
      (∏' p : EulerTailPrime, (1+eulerPrimeSqrtTerm p.val)) < Real.exp (2/61) := by
  apply infinite_prod_one_add_lt_exp
  · intro p
    have hlarge : (3722:ℝ) < p.val := by exact_mod_cast p.property.2
    have hsub : (0:ℝ) ≤ (p.val:ℝ)-1 := by linarith
    unfold eulerPrimeSqrtTerm
    positivity
  · refine ⟨⟨3733,by norm_num,by norm_num⟩,?_⟩
    norm_num only [eulerPrimeSqrtTerm]
    positivity
  · exact eulerPrimeSqrt_subtype_sum_le

end Subcubic
