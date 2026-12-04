import Pass107.LowerSieve
import Pass104.AllWindows
import Pass105.Transfer
import Pass105.LowerForms

namespace Subcubic.Pass107
open Pass95 Pass96 Pass104 Pass105 Oppermann

theorem count_floor {F f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hext : PublishedExtendedSieveForms Real.eulerMascheroniConstant F f)
    
    (hp : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110)
    {x : ℝ} (hx : 1≤x) (hs : windowStart ≤ X x) :
    (361244027/10000000000:ℝ)*countScale x < (witnessSet x).ncard := by
  obtain ⟨i,hi⟩ := windows_cover hs
  have hm := mul_lt_mul_of_pos_right (window_margin i) (scale_pos hx hs)
  have hw : 0<weight i := by exact_mod_cast (window_arithmetic i).2.2.1
  apply (mul_lt_mul_left hw).mp
  linarith only [hm, lower_sieve_at_epsilon hlower hext (scaled_density hp) hp hC i x hx hi,
    upper_deletion hp i hx hi,square_deletion hx hi,weighted_expression_le_witness_count hx hi]

section
variable {f C₂ : ℝ → ℝ}
  (hs : PublishedPrimeSetLowerInput f C₂) (he : LowerEnvelope Real.eulerMascheroniConstant f)
  
  (hp : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110)
include hs he hp hC

theorem sharp_rough_iff (hleg : FiniteLegendreInput 70000000000000)
    (hgap : GapBound 1724 (68*10^18)) {x β : ℝ} (hx : 1≤x) (hβ : 9/4≤β) :
    RoughWitness β x ↔ (18:ℝ)^(1/β)-1 < x := by
  apply sharp_transfer hx hβ
  apply (global_rough_iff_of_large hleg hgap _ (Real.one_le_rpow hx (by positivity))).mpr
  intro y hy hY
  have h := count_floor (lower_profile_sieve hs he) (profile_forms _ f) hp hC hy hY
  by_contra hn
  have hem : witnessSet y = ∅ := by
    apply Set.Subset.antisymm _ (Set.empty_subset _)
    intro a ha
    exact False.elim (hn ⟨a,ha⟩)
  rw [hem,Set.ncard_empty,Nat.cast_zero] at h
  exact (mul_pos (by norm_num : (0:ℝ)<361244027/10000000000) (scale_pos hy hY)).asymm h

/-- The bound is uniform in the exponent at a common left endpoint X. -/
theorem uniform_count {x β : ℝ} (hx : 1≤x) (hβ : 9/4≤β) (hX : windowStart ≤ x^β) :
    (361244027/10000000000:ℝ)*(9/4)*(x^β)^(5/9:ℝ)/Real.log (x^β) <
      (roughSet β x).ncard := by
  let y := x^(β/(9/4))
  have hy : 1 ≤ y := Real.one_le_rpow hx (by positivity)
  have eqX : y^(9/4:ℝ) = x^β := rescaled_power_eq (by linarith) (by norm_num)
  have h := count_floor (lower_profile_sieve hs he) (profile_forms _ f)
    hp hC hy (show windowStart ≤ X y by simpa only [X,eqX] using hX)
  have hscale : countScale y = (9/4)*(x^β)^(5/9:ℝ)/Real.log (x^β) := by
    rw [countScale, ← eqX, ← Real.rpow_mul (by linarith : 0≤y)]
    norm_num
  rw [hscale] at h
  have hcast : ((witnessSet y).ncard:ℝ) ≤ (roughSet β x).ncard := by
    exact_mod_cast count_transfer hx hβ
  convert h.trans_le hcast using 1
  ring

end
end Subcubic.Pass107
