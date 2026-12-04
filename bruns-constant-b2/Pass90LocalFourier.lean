import TwinBrunSieve.TorusLocalBridge
import TwinBrunSieve.FiveRoughKernelSieveCore

namespace TwinBrunSieve.Certificate90Fourier
open MeasureTheory
open scoped BigOperators ComplexConjugate

private theorem energy_of_identity {ι : Type*} (s : Finset ι) (c f : ι → ℂ)
    {P : ℂ} {g : ℝ} (h0 : 0≤g) (hc : ∑ i ∈ s, ‖c i‖^2 = g)
    (hid : ∑ i ∈ s, starRingEnd ℂ (c i)*f i = (g:ℂ)*P) :
    g*‖P‖^2 ≤ ∑ i ∈ s, ‖f i‖^2 := by
  by_cases hg : g=0
  · rw [hg,zero_mul]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hp := lt_of_le_of_ne h0 (Ne.symm hg)
  have h := norm_sum_le s (fun i => starRingEnd ℂ (c i)*f i)
  rw [hid] at h
  simp only [norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0] at h
  have hs := (pow_le_pow_left₀ (mul_nonneg h0 (norm_nonneg P)) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖c i‖) (fun i => ‖f i‖))
  rw [hc,mul_pow] at hs
  apply (mul_le_mul_left hp).mp
  nlinarith only [hs]

theorem translated_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] {p : ι → ℕ} [∀ i, Fact (p i).Prime]
    (e : ZMod q ≃+* ∀ i, ZMod (p i)) (K : ∀ i, Finset (ZMod (p i))) (hK : ∀ i, (K i).Nonempty)
    (s : Finset ℤ) (u : ℤ → ℂ) (hs : ∀ n ∈ s, u n≠0 → (n:ZMod q)∈crtFourierSet e K)
    (β : AddCircle (1:ℝ)) :
    (∏ i, ((p i:ℝ)/((K i).card:ℝ)-1))*‖sieveFourierPolynomial s u β‖^2 ≤
      ∑ a ∈ Finset.univ.filter (fun a : ZMod q => IsUnit a),
        ‖sieveFourierPolynomial s u (ZMod.toAddCircle a+β)‖^2 := by
  apply energy_of_identity _ (localCoeff (crtFourierSet e K)) _ (squarefree_density_nonneg K hK)
  · simpa only [Complex.normSq_eq_norm_sq] using crt_primitive_normSq_sum e K hK
  · convert crt_translated_torus_identity e K hK s u hs β using 1
    push_cast
    rfl

theorem five_rough_translated_energy {Q : ℝ} (hQ : 1≤Q) {q : ℕ} (hq : q∈fiveRoughModuli Q)
    (s : Finset ℤ) (hs : ∀ n∈s, modSixSifted Q n) (β : AddCircle (1:ℝ)) :
    letI : NeZero q := ⟨(mem_fiveRoughModuli.mp hq).2.2.1.ne_zero⟩
    (fiveRoughSieve q:ℝ)*‖sieveFourierPolynomial s (fun _ => 1) β‖^2 ≤
      ∑ a ∈ Finset.univ.filter (fun a : ZMod q => IsUnit a),
        ‖sieveFourierPolynomial s (fun _ => 1) (ZMod.toAddCircle a+β)‖^2 := by
  have hsf := (mem_fiveRoughModuli.mp hq).2.2.1
  have hcop := (mem_fiveRoughModuli.mp hq).2.2.2
  letI : NeZero q := ⟨hsf.ne_zero⟩
  have ht := translated_energy (primeFactorCRT q hsf) (fun p => modSixFourierAllowed p.val)
    (fun p => modSixFourierAllowed_nonempty (fiveRough_primeFactor_ge_five hcop p)) s (fun _ => 1)
    (fun n hn _ => primeFactorModSixSet_of_sifted (by linarith) hq (hs n hn)) β
  simpa only [fiveRoughSieve_density_product hsf hcop] using ht
end TwinBrunSieve.Certificate90Fourier
