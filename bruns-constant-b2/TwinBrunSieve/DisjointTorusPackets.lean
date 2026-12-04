import TwinBrunSieve.TorusParseval

/-! Orthogonal assembly of disjoint L2 packets. This module does not assume
or assert existence of the Vaaler majorant. -/
namespace TwinBrunSieve
open MeasureTheory
open scoped BigOperators ComplexConjugate

/-- Disjoint almost-everywhere supports give exact L2 orthogonality. -/
theorem L2_inner_zero_of_ae_disjoint {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f g : Lp ℂ 2 μ)
    (h : ∀ᵐ x ∂μ, f x = 0 ∨ g x = 0) : inner (𝕜 := ℂ) f g = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [h] with x hx
  rcases hx with hf | hg
  · simp [hf]
  · simp [hg]

/-- In particular, distinct packets supported on disjoint arcs are orthogonal. -/
theorem L2_inner_zero_of_disjoint_sets {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f g : Lp ℂ 2 μ) {A B : Set X} (hAB : Disjoint A B)
    (hf : ∀ᵐ x ∂μ, x ∉ A → f x = 0)
    (hg : ∀ᵐ x ∂μ, x ∉ B → g x = 0) : inner (𝕜 := ℂ) f g = 0 := by
  apply L2_inner_zero_of_ae_disjoint
  filter_upwards [hf,hg] with x hx hy
  by_cases ha : x ∈ A
  · exact Or.inr (hy (fun hb => Set.disjoint_left.mp hAB ha hb))
  · exact Or.inl (hx ha)

/-- Exact finite Pythagoras with no normalization of the individual packets. -/
theorem orthogonal_packet_norm_sq {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : Finset ι) (P : ι → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner (𝕜 := ℂ) (P i) (P j) = 0) :
    ‖∑ i ∈ s, P i‖^2 = ∑ i ∈ s, ‖P i‖^2 := by
  classical
  have hdiag : inner (𝕜 := ℂ) (∑ i ∈ s, P i) (∑ j ∈ s, P j) =
      ∑ i ∈ s, inner (𝕜 := ℂ) (P i) (P i) := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum]
    apply Finset.sum_eq_single i
    · intro j hj hji
      exact horth i hi j hj hji.symm
    · intro hn
      exact (hn hi).elim
  have h := congrArg (RCLike.re : ℂ → ℝ) hdiag
  simpa only [map_sum,inner_self_eq_norm_sq] using h

theorem weighted_orthogonal_packet_norm_sq {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : Finset ι) (P : ι → E) (w : ι → ℝ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner (𝕜 := ℂ) (P i) (P j) = 0) :
    ‖∑ i ∈ s, (w i : ℂ) • P i‖^2 = ∑ i ∈ s, (w i)^2*‖P i‖^2 := by
  rw [orthogonal_packet_norm_sq s (fun i => (w i : ℂ) • P i) (by
    intro i hi j hj hij
    simp only [inner_smul_left,inner_smul_right,horth i hi j hj hij,mul_zero])]
  apply Finset.sum_congr rfl
  intro i _
  simp [norm_smul,mul_pow]

/-- The exact denominator arises by weighting a packet of cost c by 1/c. -/
theorem reciprocal_packet_energy_bound {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : Finset ι) (P : ι → E) (g cost : ι → ℝ)
    (hc : ∀ i ∈ s, 0 < cost i)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner (𝕜 := ℂ) (P i) (P j) = 0)
    (henergy : ∀ i ∈ s, ‖P i‖^2 ≤ g i*cost i) :
    ‖∑ i ∈ s, ((cost i)⁻¹ : ℂ) • P i‖^2 ≤ ∑ i ∈ s, g i/cost i := by
  have hw := weighted_orthogonal_packet_norm_sq s P (fun i => (cost i)⁻¹) horth
  simp only [Complex.ofReal_inv] at hw
  rw [hw]
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left (henergy i hi) (sq_nonneg ((cost i)⁻¹))
  convert h using 1
  field_simp [(hc i hi).ne']
  <;> ring

/-- The corresponding real pairing lower bounds add with the same weights. -/
theorem reciprocal_packet_pairing_bound {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : Finset ι) (P : ι → E) (S : E)
    (g cost : ι → ℝ) (U : ℝ) (hc : ∀ i ∈ s, 0 < cost i)
    (hpair : ∀ i ∈ s, g i*U ≤ (inner (𝕜 := ℂ) (P i) S).re) :
    (∑ i ∈ s, g i/cost i)*U ≤
      (inner (𝕜 := ℂ) (∑ i ∈ s, ((cost i)⁻¹ : ℂ) • P i) S).re := by
  change _ ≤ RCLike.re (inner (𝕜 := ℂ) (∑ i ∈ s, ((cost i)⁻¹ : ℂ) • P i) S)
  rw [sum_inner,map_sum]
  have hre (i : ι) :
      RCLike.re (inner (𝕜 := ℂ) (((cost i)⁻¹ : ℂ) • P i) S) =
        (cost i)⁻¹*(inner (𝕜 := ℂ) (P i) S).re := by
    rw [inner_smul_left,map_inv₀,Complex.conj_ofReal,← Complex.ofReal_inv]
    change (((((cost i)⁻¹ : ℝ) : ℂ)*inner (𝕜 := ℂ) (P i) S).re) = _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp_rw [hre]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left (hpair i hi) (inv_nonneg.mpr (hc i hi).le)
  convert h using 1 <;> simp [div_eq_mul_inv] <;> ring

end TwinBrunSieve
