import Pass95.WindowArithmetic

namespace Subcubic.Pass95

/-- The reciprocal of k₁ from Table 16. -/
noncomputable def siftExponent : Fin 8 → ℝ
  | 0 => 5/38
  | 1 => 10/77
  | 2 => 10/79
  | 3 => 1/8
  | 4 => 1/8
  | 5 => 10/81
  | 6 => 10/81
  | 7 => 10/81

theorem window_sifting_level {X : ℝ} (i : Fin 8) (hi : inWindow i X) :
    (100003 : ℝ) < X ^ (siftExponent i) := by
  fin_cases i
  · have hlo : (126000000000000000000000000000000000000 : ℝ) ≤ X := hi.1
    have hbase : (100003 : ℝ) < (126000000000000000000000000000000000000 : ℝ) ^ ((5 : ℝ)/38) := by
      apply lt_fractional_power_of_power_lt (m := 5) (n := 38) <;> norm_num
    exact hbase.trans_le (Real.rpow_le_rpow (by norm_num) hlo (by norm_num))
  · have hlo : (10^40 : ℝ) ≤ X := hi.1
    have hbase : (100003 : ℝ) < (10^40 : ℝ) ^ ((10 : ℝ)/77) := by
      apply lt_fractional_power_of_power_lt (m := 10) (n := 77) <;> norm_num
    exact hbase.trans_le (Real.rpow_le_rpow (by norm_num) hlo (by norm_num))
  · have hlo : (10^43 : ℝ) ≤ X := hi.1
    have hbase : (100003 : ℝ) < (10^43 : ℝ) ^ ((10 : ℝ)/79) := by
      apply lt_fractional_power_of_power_lt (m := 10) (n := 79) <;> norm_num
    exact hbase.trans_le (Real.rpow_le_rpow (by norm_num) hlo (by norm_num))
  · have hlo : (10^48 : ℝ) ≤ X := hi.1
    have hbase : (100003 : ℝ) < (10^48 : ℝ) ^ ((1 : ℝ)/8) := by
      simpa using (lt_fractional_power_of_power_lt (p := (100003 : ℝ)) (u := (10^48 : ℝ))
        (m := 1) (n := 8) (by norm_num) (by norm_num) (by norm_num))
    exact hbase.trans_le (Real.rpow_le_rpow (by norm_num) hlo (by norm_num))
  · have hlo : (10^57 : ℝ) ≤ X := hi.1
    have hbase : (100003 : ℝ) < (10^57 : ℝ) ^ ((1 : ℝ)/8) := by
      simpa using (lt_fractional_power_of_power_lt (p := (100003 : ℝ)) (u := (10^57 : ℝ))
        (m := 1) (n := 8) (by norm_num) (by norm_num) (by norm_num))
    exact hbase.trans_le (Real.rpow_le_rpow (by norm_num) hlo (by norm_num))
  · have hlo : (10^43 : ℝ) ≤ X := le_trans (by norm_num : (10^43 : ℝ) ≤ 10^110) hi.1
    have hbase : (100003 : ℝ) < (10^43 : ℝ) ^ ((10 : ℝ)/81) := by
      apply lt_fractional_power_of_power_lt (m := 10) (n := 81) <;> norm_num
    exact hbase.trans_le (Real.rpow_le_rpow (by norm_num) hlo (by norm_num))
  · have hlo : (10^43 : ℝ) ≤ X := le_trans (by norm_num : (10^43 : ℝ) ≤ 10^260) hi.1
    have hbase : (100003 : ℝ) < (10^43 : ℝ) ^ ((10 : ℝ)/81) := by
      apply lt_fractional_power_of_power_lt (m := 10) (n := 81) <;> norm_num
    exact hbase.trans_le (Real.rpow_le_rpow (by norm_num) hlo (by norm_num))
  · have hlo : (10^43 : ℝ) ≤ X := le_trans (by norm_num : (10^43 : ℝ) ≤ 10^750) hi
    have hbase : (100003 : ℝ) < (10^43 : ℝ) ^ ((10 : ℝ)/81) := by
      apply lt_fractional_power_of_power_lt (m := 10) (n := 81) <;> norm_num
    exact hbase.trans_le (Real.rpow_le_rpow (by norm_num) hlo (by norm_num))

theorem wheel_coprime_of_sifted {a : ℕ} {X : ℝ} (i : Fin 8) (hi : inWindow i X)
    (hsift : ∀ p : ℕ, p.Prime → p ∣ a → X ^ (siftExponent i) ≤ p) : Nat.Coprime a 30030 := by
  by_contra hn
  obtain ⟨p, hp, ha, hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hgt := (window_sifting_level i hi).trans_le (hsift p hp ha)
  have hgt' : 100003 < p := by exact_mod_cast hgt
  exact hp.coprime_iff_not_dvd.mp (coprime_wheel_of_prime hp (by omega)) hd

end Subcubic.Pass95
