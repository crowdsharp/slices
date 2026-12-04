import Pass95.FiniteLadder

namespace Subcubic.Pass95

/-- Interface with the W1–W8 range, expressed in the manuscript's X coordinate. -/
def windowStart : ℝ := 126000000000000000000000000000000000000

theorem finite_bridge_iff (hleg : FiniteLegendreInput 70000000000000)
    (hgap : Oppermann.GapBound 1724 (68*10^18)) {x : ℝ} (hx : 1 ≤ x)
    (hX : x ^ (9/4 : ℝ) ≤ windowStart) : RoughWitness (9/4) x ↔ cutoff < x := by
  apply finite_base_rough_iff hleg hgap hx
  have hlt := lt_of_le_of_lt hX Upgraded225.ladder_base_reaches_cutoff
  exact le_of_lt ((Real.rpow_lt_rpow_iff (by linarith) (by norm_num)
    (by norm_num : (0 : ℝ) < 9/4)).mp hlt)

theorem cutoff_enclosure : (261/100 : ℝ) < cutoff ∧ cutoff < 131/50 := by
  unfold cutoff
  constructor
  · have h : (361/100 : ℝ) < (18 : ℝ) ^ (4/9 : ℝ) := by
      apply lt_fractional_power_of_power_lt (m := 4) (n := 9) <;> norm_num
    linarith
  · have h : (18 : ℝ) ^ (4/9 : ℝ) < 181/50 := by
      apply fractional_power_lt_of_power_lt (m := 4) (n := 9) <;> norm_num
    linarith

/-- The analytic large-X existence statement remains an explicit input. -/
theorem global_rough_iff_of_large (hleg : FiniteLegendreInput 70000000000000)
    (hgap : Oppermann.GapBound 1724 (68*10^18))
    (large : ∀ y : ℝ, 1 ≤ y → windowStart ≤ y ^ (9/4 : ℝ) → RoughWitness (9/4) y)
    {x : ℝ} (hx : 1 ≤ x) : RoughWitness (9/4) x ↔ cutoff < x := by
  by_cases hX : x ^ (9/4 : ℝ) ≤ windowStart
  · exact finite_bridge_iff hleg hgap hx hX
  constructor
  · rintro ⟨a, hm, _, hc⟩
    exact cutoff_necessary hx hm hc
  · intro _
    exact large x hx (le_of_not_ge hX)

private theorem rescaled_base_ge {x β : ℝ} (hx : 1 ≤ x) (hβ : 9/4 ≤ β) :
    x ≤ x ^ (β / (9/4)) := by
  have h : (1 : ℝ) ≤ β/(9/4) := (le_div_iff₀ (by norm_num)).mpr (by linarith)
  simpa using Real.rpow_le_rpow_of_exponent_le hx h

private theorem transfer_witness {x β : ℝ} (hx : 1 ≤ x) (hβ : 9/4 ≤ β)
    (hw : RoughWitness (9/4) (x ^ (β / (9/4)))) : RoughWitness β x := by
  obtain ⟨a, hm, hp, hc⟩ := hw
  exact ⟨a, reverse_minkowski_inclusion hx (by norm_num) hβ hm, hp, hc⟩

theorem finite_uniform_rough (hleg : FiniteLegendreInput 70000000000000)
    (hgap : Oppermann.GapBound 1724 (68*10^18)) {x β : ℝ}
    (hx : 1 ≤ x) (ht : cutoff < x) (hβ : 9/4 ≤ β)
    (hX : x ^ β ≤ windowStart) : RoughWitness β x := by
  have hy := rescaled_base_ge hx hβ
  apply transfer_witness hx hβ
  apply (finite_bridge_iff hleg hgap (hx.trans hy) ?_).mpr (ht.trans_le hy)
  rwa [rescaled_power_eq (by linarith) (by norm_num)]

theorem uniform_rough_of_large (hleg : FiniteLegendreInput 70000000000000)
    (hgap : Oppermann.GapBound 1724 (68*10^18))
    (large : ∀ y : ℝ, 1 ≤ y → windowStart ≤ y ^ (9/4 : ℝ) → RoughWitness (9/4) y)
    {x β : ℝ} (hx : 1 ≤ x) (ht : cutoff < x) (hβ : 9/4 ≤ β) : RoughWitness β x := by
  have hy := rescaled_base_ge hx hβ
  exact transfer_witness hx hβ ((global_rough_iff_of_large hleg hgap large (hx.trans hy)).mpr
    (ht.trans_le hy))

end Subcubic.Pass95
