import Subcubic.EulerProductConstants
import Subcubic.SelbergMomentProducts
import Subcubic.Wheel210DenominatorMajorant

/-! Uniform bounds for the two Upsilon moments after removing 3, 5 and 7. -/
namespace Subcubic.Wheel210
open scoped BigOperators

theorem wheel_moment_product_remove_small (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 7 < p) (f : ℕ → ℝ) :
    (∏ p ∈ ({3,5,7} : Finset ℕ), (1+f p)) * (∏ p ∈ s, (1+f p)) =
      ∏ p ∈ ({3,5,7} : Finset ℕ) ∪ s, (1+f p) := by
  apply (Finset.prod_union ?_).symm
  apply Finset.disjoint_left.mpr
  intro p hp hps
  have hh := (hs p hps).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> omega

theorem wheel_moment_union_prime_odd (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 7 < p) :
    ∀ p ∈ ({3,5,7} : Finset ℕ) ∪ s, p.Prime ∧ Odd p := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [Nat.odd_iff]
  · have hh := hs p hp
    exact ⟨hh.1, hh.1.odd_of_ne_two (by omega)⟩

theorem wheel_first_product_bound (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 7 < p) :
    (∏ p ∈ s, (1+eulerPrimeOneTerm p)) ≤ (107/100 : ℝ) := by
  have h := eulerPrimeOne_finite_constant _ (wheel_moment_union_prime_odd s hs)
  rw [← wheel_moment_product_remove_small s hs] at h
  norm_num [eulerPrimeOneTerm] at h ⊢
  linarith

theorem wheel_small_sqrt_product_lower :
    (121/56 : ℝ) ≤ ∏ p ∈ ({3,5,7} : Finset ℕ), (1+eulerPrimeSqrtTerm p) := by
  have h3 : Real.sqrt 3 ≤ (7/4 : ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg (3:ℝ)]
  have h5 : Real.sqrt 5 ≤ (9/4 : ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg (5:ℝ)]
  have h7 : Real.sqrt 7 ≤ (8/3 : ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7), Real.sqrt_nonneg (7:ℝ)]
  have b3 : (4/7:ℝ) ≤ eulerPrimeSqrtTerm 3 := by
    unfold eulerPrimeSqrtTerm
    norm_num
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2*Real.sqrt 3)).mpr
    linarith
  have b5 : (2/9:ℝ) ≤ eulerPrimeSqrtTerm 5 := by
    unfold eulerPrimeSqrtTerm
    norm_num
    apply (le_div_iff₀ (by positivity : (0:ℝ)<4*Real.sqrt 5)).mpr
    linarith
  have b7 : (1/8:ℝ) ≤ eulerPrimeSqrtTerm 7 := by
    unfold eulerPrimeSqrtTerm
    norm_num
    apply (le_div_iff₀ (by positivity : (0:ℝ)<6*Real.sqrt 7)).mpr
    linarith
  have h := mul_le_mul (add_le_add_left b3 1) (add_le_add_left b5 1)
    (by norm_num : (0:ℝ) ≤ 1+2/9) (by linarith)
  have h' := mul_le_mul h (add_le_add_left b7 1)
    (by norm_num : (0:ℝ) ≤ 1+1/8) (by positivity : 0 ≤ (1+eulerPrimeSqrtTerm 3)*(1+eulerPrimeSqrtTerm 5))
  norm_num at h'
  simpa [Finset.prod_insert, mul_assoc] using h'

theorem wheel_sqrt_product_bound (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 7 < p) :
    (∏ p ∈ s, (1+eulerPrimeSqrtTerm p)) ≤ (3/2 : ℝ) := by
  have h := eulerPrimeSqrt_finite_constant _ (wheel_moment_union_prime_odd s hs)
  rw [← wheel_moment_product_remove_small s hs] at h
  have hn : 0 ≤ ∏ p ∈ s, (1+eulerPrimeSqrtTerm p) :=
    Finset.prod_nonneg (fun p _ => by linarith [eulerPrimeSqrtTerm_nonneg p])
  have hl := mul_le_mul_of_nonneg_right wheel_small_sqrt_product_lower hn
  linarith

theorem wheelSelbergMoment_le_primeProduct {W : ℝ} (hW : 0 ≤ W)
    {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) (hf0 : ∀ n, 0 ≤ f n) :
    (∑ a ∈ radicals W, f a) ≤ ∏ p ∈ wheelPrimeSupport W, (1+f p) := by
  classical
  rw [Finset.prod_one_add]
  calc
    (∑ a ∈ radicals W, f a) =
        ∑ t ∈ (radicals W).image Nat.primeFactors, ∏ p ∈ t, f p := by
      rw [Finset.sum_image ((oddRadicals_primeFactors_injOn hW).mono (radicals_subset W))]
      apply Finset.sum_congr rfl
      intro a ha
      have hs := ((mem_radicals hW).mp ha).2.2.1
      have h := hf.map_prod_of_prime a.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
      rwa [Nat.prod_primeFactors_of_squarefree hs] at h
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_powerset.mpr (fun p hp => Finset.mem_biUnion.mpr ⟨a,ha,hp⟩)
      · intro t _ _
        exact Finset.prod_nonneg (fun p _ => hf0 p)

theorem wheel_first_moment_bound {W : ℝ} (hW : 0 ≤ W) :
    (∑ a ∈ radicals W, selbergPsi a/(a:ℝ)) ≤ (107/100:ℝ) := by
  have h := wheelSelbergMoment_le_primeProduct hW selbergFirstMoment_isMultiplicative
    (fun n => div_nonneg (selbergPsi_nonneg n) (Nat.cast_nonneg n))
  change (∑ a ∈ radicals W, selbergPsi a/(a:ℝ)) ≤ _ at h
  have he : (∏ p ∈ wheelPrimeSupport W, (1+selbergFirstMomentArithmetic p)) =
      ∏ p ∈ wheelPrimeSupport W, (1+eulerPrimeOneTerm p) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hh := wheelPrimeSupport_prime_large hW hp
    rw [selbergFirstMoment_odd_prime hh.1 (hh.1.odd_of_ne_two (by omega))]
  rw [he] at h
  exact h.trans (wheel_first_product_bound _ (fun p hp => wheelPrimeSupport_prime_large hW hp))

theorem wheel_sqrt_moment_bound {W : ℝ} (hW : 0 ≤ W) :
    (∑ a ∈ radicals W, selbergPsi a/Real.sqrt (a:ℝ)) ≤ (3/2:ℝ) := by
  have h := wheelSelbergMoment_le_primeProduct hW selbergSqrtMoment_isMultiplicative
    (fun n => div_nonneg (selbergPsi_nonneg n) (Real.sqrt_nonneg _))
  change (∑ a ∈ radicals W, selbergPsi a/Real.sqrt (a:ℝ)) ≤ _ at h
  have he : (∏ p ∈ wheelPrimeSupport W, (1+selbergSqrtMomentArithmetic p)) =
      ∏ p ∈ wheelPrimeSupport W, (1+eulerPrimeSqrtTerm p) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hh := wheelPrimeSupport_prime_large hW hp
    rw [selbergSqrtMoment_odd_prime hh.1 (hh.1.odd_of_ne_two (by omega))]
  rw [he] at h
  exact h.trans (wheel_sqrt_product_bound _ (fun p hp => wheelPrimeSupport_prime_large hW hp))

end Subcubic.Wheel210
