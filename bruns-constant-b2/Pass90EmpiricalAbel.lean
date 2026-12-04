import Pass90Discrepancy

namespace TwinBrunSieve.Certificate90Fourier
open MeasureTheory Set
open scoped BigOperators

private theorem primitive_step {f g : ℝ→ℂ} (hd : ∀ t, HasDerivAt f (g t) t) (hc : Continuous g)
    {z : ℝ} (hz : z∈Icc (0:ℝ) 1) :
    (∫ t in Icc (0:ℝ) 1, (Ici z).indicator g t) = f 1-f z := by
  rw [setIntegral_indicator measurableSet_Ici]
  have he : Icc (0:ℝ) 1 ∩ Ici z = Icc z 1 := by ext t; exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hz.1.trans h.1,h.2⟩,h.1⟩⟩
  rw [he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hz.2]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)

private theorem primitive_uniform {f g : ℝ→ℂ} (hd : ∀ t, HasDerivAt f (g t) t) (hc : Continuous g) :
    (∫ t in Icc (0:ℝ) 1, t • g t) + (∫ t in Icc (0:ℝ) 1, f t) = f 1 := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have htg : Continuous (fun t : ℝ => t • g t) := continuous_id.smul hc
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (f:=fun t : ℝ => t • f t) (f':=fun t => t • g t + f t)
    (fun t _ => by simpa using (hasDerivAt_id t).smul (hd t))
    ((htg.add hf).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (htg.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)] at hh
  simpa only [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,one_smul,zero_smul,sub_zero] using hh

theorem empirical_abel_identity {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (z : ι→ℝ)
    (hz : ∀ i∈s, z i∈Icc (0:ℝ) 1) {f g : ℝ→ℂ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hc : Continuous g) :
    ((s.card:ℝ)⁻¹ • ∑ i ∈ s, f (z i)) - (∫ t in Icc (0:ℝ) 1, f t) =
      ∫ t in Icc (0:ℝ) 1, (t-empiricalShare s z t) • g t := by
  classical
  let D := Icc (0:ℝ) 1
  have hi (i : ι) : IntegrableOn ((Ici (z i)).indicator g) D :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).indicator measurableSet_Ici
  have he (t : ℝ) : empiricalShare s z t • g t =
      (s.card:ℝ)⁻¹ • ∑ i ∈ s, (Ici (z i)).indicator g t := by
    unfold empiricalShare
    rw [div_eq_inv_mul, mul_smul,Finset.natCast_card_filter,Finset.sum_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : z i ≤ t <;> simp [Set.indicator, Set.mem_Ici, h]
  have hi' : IntegrableOn (fun t => empiricalShare s z t • g t) D := by
    simp_rw [he]
    exact (integrable_finset_sum _ (fun i _ => hi i)).smul _
  have hh : (∫ t in D, empiricalShare s z t • g t) =
      f 1 - (s.card:ℝ)⁻¹ • ∑ i ∈ s, f (z i) := by
    simp_rw [he]
    rw [integral_smul,integral_finset_sum _ (fun i _ => hi i)]
    rw [Finset.sum_congr rfl (fun i h => primitive_step hd hc (hz i h)),Finset.sum_sub_distrib,
      smul_sub,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀,one_smul]
    exact_mod_cast (Finset.card_pos.mpr hs).ne'
  have htg : Continuous (fun t : ℝ => t • g t) := continuous_id.smul hc
  simp_rw [sub_smul]
  rw [integral_sub (htg.continuousOn.integrableOn_compact isCompact_Icc) hi',hh]
  have hp := primitive_uniform hd hc
  linear_combination -hp

end TwinBrunSieve.Certificate90Fourier
