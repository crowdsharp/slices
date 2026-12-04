import TwinBrunSieve.TorusKernelTranslation

/-! Explicit packets from translated continuous kernels and finite coefficients. -/
namespace TwinBrunSieve
open MeasureTheory
open scoped BigOperators ComplexConjugate
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

noncomputable def torusKernelPacket {ι : Type*} (A : Finset ι) (c : ι → ℂ)
    (center : ι → AddCircle (1 : ℝ)) (f : C(AddCircle (1 : ℝ), ℂ)) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  ∑ a ∈ A, c a • torusKernelLp (torusKernelShift f (center a))

/-- Exact energy, not an assumed packet energy bound. -/
theorem torusKernelPacket_energy {ι : Type*} (A : Finset ι) (c : ι → ℂ)
    (center : ι → AddCircle (1 : ℝ)) (f : C(AddCircle (1 : ℝ), ℂ)) {δ : ℝ}
    (hf : ∀ x, x ∉ Metric.ball 0 δ → f x = 0)
    (hdis : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (Metric.ball (center a) δ) (Metric.ball (center b) δ)) :
    ‖torusKernelPacket A c center f‖^2 = (∑ a ∈ A, ‖c a‖^2)*‖torusKernelLp f‖^2 := by
  unfold torusKernelPacket
  rw [orthogonal_packet_norm_sq A _ (by
    intro a ha b hb hab
    simp only [inner_smul_left,inner_smul_right,
      torusKernelShift_orthogonal f f (center a) (center b) hf hf (hdis a ha b hb hab),mul_zero])]
  simp only [norm_smul,mul_pow,torusKernelShift_energy]
  rw [Finset.sum_mul]

/-- Packets from different modulus groups are orthogonal when all their arcs are disjoint. -/
theorem torusKernelPacket_cross_orthogonal {ι κ : Type*}
    (A : Finset ι) (B : Finset κ) (c : ι → ℂ) (d : κ → ℂ)
    (center : ι → AddCircle (1 : ℝ)) (center' : κ → AddCircle (1 : ℝ))
    (f g : C(AddCircle (1 : ℝ), ℂ)) {δ ε : ℝ}
    (hf : ∀ x, x ∉ Metric.ball 0 δ → f x = 0)
    (hg : ∀ x, x ∉ Metric.ball 0 ε → g x = 0)
    (hdis : ∀ a ∈ A, ∀ b ∈ B,
      Disjoint (Metric.ball (center a) δ) (Metric.ball (center' b) ε)) :
    inner (𝕜 := ℂ) (torusKernelPacket A c center f) (torusKernelPacket B d center' g) = 0 := by
  unfold torusKernelPacket
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro a ha
  rw [inner_smul_left,inner_sum]
  have hzero : (∑ b ∈ B, inner (𝕜 := ℂ) (torusKernelLp (torusKernelShift f (center a)))
      (d b • torusKernelLp (torusKernelShift g (center' b)))) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    simp only [inner_smul_right,
      torusKernelShift_orthogonal f g (center a) (center' b) hf hg (hdis a ha b hb),mul_zero]
  rw [hzero,mul_zero]

/-- The arithmetic local identity transfers through the actual Haar integral. -/
theorem torusKernelPacket_pairing {ι : Type*} (A : Finset ι) (c : ι → ℂ)
    (center : ι → AddCircle (1 : ℝ)) (f S : C(AddCircle (1 : ℝ), ℂ)) (g : ℂ)
    (hlocal : ∀ x, (∑ a ∈ A, starRingEnd ℂ (c a)*S (center a+x)) = g*S x) :
    inner (𝕜 := ℂ) (torusKernelPacket A c center f) (torusKernelLp S) =
      g*inner (𝕜 := ℂ) (torusKernelLp f) (torusKernelLp S) := by
  have hint (a : ι) : Integrable (fun x => starRingEnd ℂ (c a)*
      (S (center a+x)*starRingEnd ℂ (f x))) AddCircle.haarAddCircle := by
    apply torus_continuous_integrable
    exact continuous_const.mul ((S.continuous.comp (continuous_const.add continuous_id)).mul
      (Complex.continuous_conj.comp f.continuous))
  unfold torusKernelPacket
  simp only [sum_inner,inner_smul_left,torusKernelShift_pairing]
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum A (fun a _ => hint a)]
  have he (x : AddCircle (1 : ℝ)) :
      (∑ a ∈ A, starRingEnd ℂ (c a)*(S (center a+x)*starRingEnd ℂ (f x))) =
        g*(S x*starRingEnd ℂ (f x)) := by
    simp only [← mul_assoc,← Finset.sum_mul,hlocal]
  simp_rw [he]
  rw [integral_const_mul,torusKernelLp_inner]

theorem torusKernelPacket_pairing_lower {ι : Type*} (A : Finset ι) (c : ι → ℂ)
    (center : ι → AddCircle (1 : ℝ)) (f S : C(AddCircle (1 : ℝ), ℂ)) {g U : ℝ}
    (hg : 0 ≤ g)
    (hlocal : ∀ x, (∑ a ∈ A, starRingEnd ℂ (c a)*S (center a+x)) = (g : ℂ)*S x)
    (hmajor : U ≤ (inner (𝕜 := ℂ) (torusKernelLp f) (torusKernelLp S)).re) :
    g*U ≤ (inner (𝕜 := ℂ) (torusKernelPacket A c center f) (torusKernelLp S)).re := by
  rw [torusKernelPacket_pairing A c center f S g hlocal]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left hmajor hg

end TwinBrunSieve
