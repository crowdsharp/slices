import HoffmanSingletonMooreDag.Specs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HoffmanSingletonMooreDag.HoffmanSingletonEigenvalueIntegralityWitness

private theorem odd_disc_div15_ok : HoffmanSingletonMooreDag.Specs.OddDiscriminantDividesFifteenAdapterSpec := by
  intro d s hd hs hdiv
  have hn : 2 * d ≤ d ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right d hd
  rw [ite_eq_left hn] at hdiv
  have hdivZ : (s : ℤ) ∣ (d : ℤ)^2 - 2 * (d : ℤ) := by
    have hh : (s : ℤ) ∣ ((d^2 - 2*d : ℕ) : ℤ) := by exact_mod_cast hdiv
    simpa only [Nat.cast_sub hn, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hh
  have hs3 : 3 ≤ 4*d := by omega
  have hnEq : s^2 + 3 = 4*d := by omega
  have hz : (s : ℤ)^2 + 3 = 4*(d : ℤ) := by exact_mod_cast hnEq
  have hpoly : 16 * ((d : ℤ)^2 - 2*(d : ℤ)) =
      (s : ℤ) * ((s : ℤ)^3 - 2*(s : ℤ)) - 15 := by
    calc
      _ = (4*(d : ℤ))^2 - 8*(4*(d : ℤ)) := by ring
      _ = _ := by rw [← hz]; ring
  have hm : (s : ℤ) ∣ (s : ℤ) * ((s : ℤ)^3 - 2*(s : ℤ)) - 15 := by
    rw [← hpoly]
    exact dvd_mul_of_dvd_right hdivZ _
  have ht : (s : ℤ) ∣ (15 : ℤ) := by
    have h1 : (s : ℤ) ∣ (s : ℤ) * ((s : ℤ)^3 - 2*(s : ℤ)) := dvd_mul_right _ _
    simpa using dvd_sub h1 hm
  have ht' : s ∣ 15 := by exact_mod_cast ht
  have hle : s ≤ 15 := Nat.le_of_dvd (by decide) ht'
  interval_cases s <;> norm_num at ht' <;> norm_num at hs <;> omega

theorem hoffman_singleton_int_ok :
    HoffmanSingletonMooreDag.Specs.HoffmanSingletonEigenvalueIntegralityWitnessSpec := by
  intro d m₁ m₂ hd hsum htrace
  let D := 4*d-3
  have hD : (D : ℝ) = 4*(d : ℝ)-3 := by
    have h : 3 ≤ 4*d := by omega
    simp only [D, Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat]
  have hsumR : (m₁ : ℝ) + m₂ = (d : ℝ)^2 := by exact_mod_cast hsum
  have he : ((m₁ : ℝ) - m₂) * Real.sqrt (D : ℝ) = (d : ℝ)^2 - 2*(d : ℝ) := by
    rw [hD]
    linarith only [htrace, hsumR]
  by_cases hcase : d = 2
  · exact Or.inl hcase
  · right
    have h₀ : 0 < (d : ℝ) - 2 := sub_pos.mpr (by
      exact_mod_cast (show 2 < d by omega))
    have h₁ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hpos : 0 < (d : ℝ)^2 - 2*(d : ℝ) := by
      nlinarith only [mul_pos h₁ h₀]
    have hne : (m₁ : ℝ) - m₂ ≠ 0 := by
      intro h
      rw [h, zero_mul] at he
      linarith
    let q : ℚ := ((d : ℚ)^2 - 2*(d : ℚ)) / ((m₁ : ℚ) - m₂)
    have hq : (q : ℝ) = Real.sqrt (D : ℝ) := by
      dsimp [q]
      push_cast
      exact (div_eq_iff hne).mpr (by linarith only [he])
    have hsq : IsSquare D := by
      by_contra h
      exact (irrational_sqrt_natCast_iff.mpr h) ⟨q, hq⟩
    obtain ⟨s, hs⟩ := hsq
    have hs2 : s^2 = D := by simpa only [pow_two] using hs.symm
    have hsqrt : Real.sqrt (D : ℝ) = s := by
      rw [← hs2, Nat.cast_pow, Real.sqrt_sq_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hsqrt] at he
    have hdivZ : (s : ℤ) ∣ (d : ℤ)^2 - 2*(d : ℤ) := by
      refine ⟨(m₁ : ℤ) - m₂, ?_⟩
      have hh : (d : ℝ)^2 - 2*(d : ℝ) = (s : ℝ) * ((m₁ : ℝ) - m₂) := by
        linarith only [he]
      exact_mod_cast hh
    have hn : 2*d ≤ d^2 := by simpa only [pow_two] using Nat.mul_le_mul_right d hd
    apply odd_disc_div15_ok d s hd hs2
    rw [ite_eq_left hn]
    have hc : (s : ℤ) ∣ ((d^2 - 2*d : ℕ) : ℤ) := by
      simpa only [Nat.cast_sub hn, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hdivZ
    exact_mod_cast hc

end HoffmanSingletonMooreDag.HoffmanSingletonEigenvalueIntegralityWitness
