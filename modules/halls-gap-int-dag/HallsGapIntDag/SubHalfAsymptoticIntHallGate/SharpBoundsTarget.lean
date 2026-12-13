import HallsGapIntDag.Specs

open scoped Classical

namespace HallsGapIntDag.SubHalfAsymptoticIntHallGate


theorem subhalf_asymptotic_int_hall_gate_ok : HallsGapIntDag.Specs.SubHalfAsymptoticIntHallGateSpec := by
  intro hHalf hSym hBound hTail
  apply hSym
  intro ε hε
  by_cases hh : (1 : ℝ) / 2 ≤ ε
  · obtain ⟨c, hc, h⟩ := hHalf ε hh
    exact ⟨c, hc, fun x y hx _ hne => h x y hx hne⟩
  have hs : ε < (1 : ℝ) / 2 := lt_of_not_ge hh
  obtain ⟨N, c₁, hN, hc₁, h₁⟩ := hTail ε hε hs
  obtain ⟨c₀, hc₀, h₀⟩ := hBound N ε hN hε hs
  let c := min 1 (min c₀ c₁)
  have hc (x : ℤ) (hx : 1 ≤ x) : 0 ≤ (x : ℝ) ^ ((1 : ℝ) / 2 - ε) := by
    have h : (0 : ℝ) ≤ x := by exact_mod_cast (show 0 ≤ x by omega)
    positivity
  refine ⟨c, lt_min (by norm_num) (lt_min hc₀ hc₁), fun x y hx hy hne => ?_⟩
  by_cases hxN : x ≤ N
  · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (hc x hx)).trans
      (h₀ x y hx hxN hne)
  by_cases hpos : 1 ≤ y
  · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (hc x hx)).trans
      (h₁ x y (by omega) hpos hne)
  have hy0 : y = 0 := by omega
  subst y
  simp only [Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hp : (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (x : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx' (by norm_num; linarith)
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hc x hx)).trans (by simpa using hp)

end HallsGapIntDag.SubHalfAsymptoticIntHallGate
