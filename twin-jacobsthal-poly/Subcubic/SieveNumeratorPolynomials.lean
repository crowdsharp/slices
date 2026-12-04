import Subcubic.SievePolynomialBounds

/-! Integrated polynomial bounds for the extended sieve numerator on [3,4].
These replace the inner numerical quadrature by explicit proved polynomials. -/
namespace Subcubic
open Set

noncomputable def sievePrimitiveLower (t : ℝ) : ℝ :=
  t^2/4-t^3/6+5*t^4/48-t^5/15+13*t^6/576-5*t^7/672+t^8/512

theorem sievePrimitiveLower_hasDerivAt (t : ℝ) :
    HasDerivAt sievePrimitiveLower (sieveLogLower t*sieveReciprocalLower t) t := by
  convert (((((((((hasDerivAt_id t).pow 2).div_const 4).sub (((hasDerivAt_id t).pow 3).div_const 6)).add ((((hasDerivAt_id t).pow 4).const_mul 5).div_const 48)).sub (((hasDerivAt_id t).pow 5).div_const 15)).add ((((hasDerivAt_id t).pow 6).const_mul 13).div_const 576)).sub ((((hasDerivAt_id t).pow 7).const_mul 5).div_const 672)).add (((hasDerivAt_id t).pow 8).div_const 512)) using 1 <;>
    dsimp [sievePrimitiveLower,sieveLogLower,sieveReciprocalLower] <;> ring

noncomputable def sievePrimitiveUpper (t : ℝ) : ℝ :=
  t^2/4-t^3/6+5*t^4/48-t^5/15+2*t^6/45-113*t^7/6720+49*t^8/7680-13*t^9/5760+t^10/1600

theorem sievePrimitiveUpper_hasDerivAt (t : ℝ) :
    HasDerivAt sievePrimitiveUpper (sieveLogUpper t*sieveReciprocalUpper t) t := by
  convert (((((((((((hasDerivAt_id t).pow 2).div_const 4).sub (((hasDerivAt_id t).pow 3).div_const 6)).add ((((hasDerivAt_id t).pow 4).const_mul 5).div_const 48)).sub (((hasDerivAt_id t).pow 5).div_const 15)).add ((((hasDerivAt_id t).pow 6).const_mul 2).div_const 45)).sub ((((hasDerivAt_id t).pow 7).const_mul 113).div_const 6720)).add ((((hasDerivAt_id t).pow 8).const_mul 49).div_const 7680)).sub ((((hasDerivAt_id t).pow 9).const_mul 13).div_const 5760)).add (((hasDerivAt_id t).pow 10).div_const 1600)) using 1 <;>
    dsimp [sievePrimitiveUpper,sieveLogUpper,sieveReciprocalUpper] <;> ring

theorem sieveNumerator_lower_of_derivative {P Q : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (Q t) t) (hzero : P 0=0)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, Q t ≤ sieveIntegrand (2+t))
    {u : ℝ} (hu : u ∈ Icc 3 4) : 1+P (u-3) ≤ sieveNumerator u := by
  have hd (v : ℝ) (hv : 3 ≤ v) :
      HasDerivAt (fun x => sieveNumerator x-(1+P (x-3)))
        (sieveIntegrand (v-1)-Q (v-3)) v := by
    convert (sieveNumerator_hasDerivAt hv).sub
      (((hP (v-3)).comp v ((hasDerivAt_id v).sub_const 3)).const_add 1) using 1 <;> ring
  have hm : MonotoneOn (fun v => sieveNumerator v-(1+P (v-3))) (Icc 3 4) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 3 4)
      (fun v hv => (hd v hv.1).continuousAt.continuousWithinAt)
      (fun v hv => (hd v (interior_subset hv).1).hasDerivWithinAt)
    intro v hv
    have hvi : v ∈ Icc (3 : ℝ) 4 := interior_subset hv
    have h := hQ (v-3) ⟨by linarith [hvi.1],by linarith [hvi.2]⟩
    rw [show 2+(v-3)=v-1 by ring] at h
    exact sub_nonneg.mpr h
  have h := hm (show (3 : ℝ) ∈ Icc 3 4 by norm_num) hu hu.1
  simpa only [sieveNumerator_three,sub_self,hzero,add_zero,sub_nonneg] using h

theorem sieveNumerator_upper_of_derivative {P Q : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (Q t) t) (hzero : P 0=0)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, sieveIntegrand (2+t) ≤ Q t)
    {u : ℝ} (hu : u ∈ Icc 3 4) : sieveNumerator u ≤ 1+P (u-3) := by
  have hd (v : ℝ) (hv : 3 ≤ v) :
      HasDerivAt (fun x => 1+P (x-3)-sieveNumerator x)
        (Q (v-3)-sieveIntegrand (v-1)) v := by
    convert (((hP (v-3)).comp v ((hasDerivAt_id v).sub_const 3)).const_add 1).sub
      (sieveNumerator_hasDerivAt hv) using 1 <;> ring
  have hm : MonotoneOn (fun v => 1+P (v-3)-sieveNumerator v) (Icc 3 4) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 3 4)
      (fun v hv => (hd v hv.1).continuousAt.continuousWithinAt)
      (fun v hv => (hd v (interior_subset hv).1).hasDerivWithinAt)
    intro v hv
    have hvi : v ∈ Icc (3 : ℝ) 4 := interior_subset hv
    have h := hQ (v-3) ⟨by linarith [hvi.1],by linarith [hvi.2]⟩
    rw [show 2+(v-3)=v-1 by ring] at h
    exact sub_nonneg.mpr h
  have h := hm (show (3 : ℝ) ∈ Icc 3 4 by norm_num) hu hu.1
  simpa only [sieveNumerator_three,sub_self,hzero,add_zero,sub_nonneg] using h

theorem sieveNumerator_polynomial_bounds {u : ℝ} (hu : u ∈ Icc 3 4) :
    1+sievePrimitiveLower (u-3) ≤ sieveNumerator u ∧
    sieveNumerator u ≤ 1+sievePrimitiveUpper (u-3) :=
  ⟨sieveNumerator_lower_of_derivative sievePrimitiveLower_hasDerivAt
    (by norm_num [sievePrimitiveLower]) (fun _ ht => (sieve_integrand_polynomial_bounds ht).1) hu,
   sieveNumerator_upper_of_derivative sievePrimitiveUpper_hasDerivAt
    (by norm_num [sievePrimitiveUpper]) (fun _ ht => (sieve_integrand_polynomial_bounds ht).2) hu⟩

end Subcubic
