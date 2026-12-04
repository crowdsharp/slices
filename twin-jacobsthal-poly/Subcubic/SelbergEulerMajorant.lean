import Subcubic.SelbergMomentProducts
import Subcubic.EulerProductConstants

/-! Comparison with the actual convergent infinite Euler products E1 and E2. -/
namespace Subcubic
open scoped BigOperators

theorem finite_product_le_convergent_product {ι : Type*} {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hm : Multipliable (fun i => 1+f i)) (s : Finset ι) :
    (∏ i ∈ s, (1+f i)) ≤ ∏' i, (1+f i) := by
  classical
  apply ge_of_tendsto hm.hasProd
  exact Filter.eventually_atTop.mpr ⟨s,fun t hst =>
    nonnegative_prod_subset hst (fun i _ => by linarith [hf i])⟩

theorem odd_prime_product_le_euler {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p)
    (hm : Multipliable (fun p : OddEulerPrime => 1+f p.val))
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ Odd p) :
    (∏ p ∈ s, (1+f p)) ≤ ∏' p : OddEulerPrime, (1+f p.val) := by
  classical
  let i : {p // p ∈ s} → OddEulerPrime := fun p => ⟨p.val,hs p.val p.property⟩
  have hi : Function.Injective i := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun p : OddEulerPrime => p.val) hab
  have h := finite_product_le_convergent_product (fun p : OddEulerPrime => hf p.val)
    hm (s.attach.image i)
  rw [Finset.prod_image hi.injOn] at h
  change (∏ p ∈ s.attach, (1+f p.val)) ≤ _ at h
  rwa [Finset.prod_attach s (fun p => 1+f p)] at h

theorem selbergFirstMoment_le_euler {W : ℝ} (hW : 0 ≤ W) :
    (∑ a ∈ oddRadicals W, selbergPsi a/(a:ℝ)) ≤ selbergEulerOne :=
  (selbergFirstMoment_le_primeProduct hW).trans
    (odd_prime_product_le_euler eulerPrimeOneTerm_nonneg
      selbergEulerOne_converges_and_bound.1 _
      (fun _ hp => oddSelbergPrimeSupport_prime_odd hW hp))

theorem selbergSqrtMoment_le_euler {W : ℝ} (hW : 0 ≤ W) :
    (∑ a ∈ oddRadicals W, selbergPsi a/Real.sqrt (a:ℝ)) ≤ selbergEulerSqrt :=
  (selbergSqrtMoment_le_primeProduct hW).trans
    (odd_prime_product_le_euler eulerPrimeSqrtTerm_nonneg
      selbergEulerSqrt_converges_and_bound.1 _
      (fun _ hp => oddSelbergPrimeSupport_prime_odd hW hp))

theorem oddSelbergUpsilon_le_euler_majorant {W : ℝ} (hW : 0 ≤ W) :
    oddSelbergUpsilon W ≤ (4/9:ℝ)*W*selbergEulerOne +
      (8/9:ℝ)*Real.sqrt W*selbergEulerSqrt := by
  apply (oddSelbergUpsilon_le_sqrt_moments hW).trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (selbergFirstMoment_le_euler hW) (by positivity)
  · exact mul_le_mul_of_nonneg_left (selbergSqrtMoment_le_euler hW) (by positivity)

end Subcubic
