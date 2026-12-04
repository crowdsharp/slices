import Goldbach.V61MidpointFirstRung
import Goldbach.Rung4DeletedScore
import Goldbach.Rung5DeletedScore

noncomputable section
namespace Goldbach.MidpointSift
open ArithmeticSupports SelbergCounting SourcePower

theorem centered_width_of_nat_power {B n L : ℕ} (hn : B ≤ n)
    (hpow : (15 + 6 * L) ^ 25 ≤ B ^ 23) :
    (15 + 6 * (L : ℝ)) ≤ (n : ℝ) ^ (23 / 25 : ℝ) := by
  let a : ℝ := 15 + 6 * (L : ℝ)
  have ha : 0 ≤ a := by positivity
  have hnR : (B : ℝ) ≤ n := by exact_mod_cast hn
  have hnat : a ^ (25 : ℕ) ≤ (B : ℝ) ^ (23 : ℕ) := by
    change (15 + 6 * (L : ℝ)) ^ (25 : ℕ) ≤ (B : ℝ) ^ (23 : ℕ)
    exact_mod_cast hpow
  have hp := hnat.trans (pow_le_pow_left₀ (Nat.cast_nonneg B) hnR 23)
  have hr := Real.rpow_le_rpow (pow_nonneg ha _) hp (by norm_num : (0 : ℝ) ≤ 1 / 25)
  have hleft : (a ^ (25 : ℕ)) ^ (1 / 25 : ℝ) = a := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.pow_rpow_inv_natCast ha (by decide : (25 : ℕ) ≠ 0)
  have hright : (((n : ℝ) ^ (23 : ℕ)) ^ (1 / 25 : ℝ)) = (n : ℝ) ^ (23 / 25 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  rwa [hleft, hright] at hr

theorem centered_length_of_width {n L : ℕ} {θ : ℝ}
    (h : 15 + 6 * (L : ℝ) ≤ (n : ℝ) ^ θ) : L ≤ centeredLength n θ := by
  apply (Nat.le_floor_iff (by linarith only [h, (Nat.cast_nonneg L : (0 : ℝ) ≤ L)] :
    (0 : ℝ) ≤ ((n : ℝ) ^ θ - 15) / 6)).mpr
  linarith only [h]

private theorem centered_of_rung4 {n : ℕ} {θ : ℝ}
    (hn : 1 ≤ n) (hu : n ≤ 316227766) (he : Even n) (hθ : θ ≤ 1)
    (hwidth : 15 ≤ (n : ℝ) ^ θ) (hL : 8333331 ≤ centeredLength n θ) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ θ := by
  have htop : (n : ℝ) ≤ Rung4.sourceTop :=
    (show (n : ℝ) ≤ 316227766 by exact_mod_cast hu).trans (by norm_num [Rung4.sourceTop])
  have hlen : (0 : ℝ) < centeredLength n θ := by
    exact_mod_cast (show 0 < centeredLength n θ by omega)
  exact centered_witness_of_rung hn he hθ hwidth hlen (rate := 87 / 500)
    (fun p hp => (Rung4.primes_valid p hp).2) (by norm_num)
    (Rung4.Budget.computed_joint_count_lower n 1
      (midpointStart n ⌊(n : ℝ) ^ θ / 2⌋₊) (centeredLength n θ)
      (by omega) htop (Or.inl rfl) hL)

private theorem centered_of_rung5 {n : ℕ} {θ : ℝ}
    (hn : 1 ≤ n) (hu : n ≤ 1000000000) (he : Even n) (hθ : θ ≤ 1)
    (hwidth : 15 ≤ (n : ℝ) ^ θ) (hL : 26352311 ≤ centeredLength n θ) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ θ := by
  have htop : (n : ℝ) ≤ Rung5.sourceTop :=
    (show (n : ℝ) ≤ 1000000000 by exact_mod_cast hu).trans (by norm_num [Rung5.sourceTop])
  have hlen : (0 : ℝ) < centeredLength n θ := by
    exact_mod_cast (show 0 < centeredLength n θ by omega)
  exact centered_witness_of_rung hn he hθ hwidth hlen (rate := 7 / 500)
    (fun p hp => (Rung5.primes_valid p hp).2) (by norm_num)
    (Rung5.Budget.computed_joint_count_lower n 1
      (midpointStart n ⌊(n : ℝ) ^ θ / 2⌋₊) (centeredLength n θ)
      (by omega) htop (Or.inl rfl) hL)

/-- The next two checked integer-DP rungs extend the continuous 0.975 range. -/
theorem centered_975_le_1000000000 {n : ℕ}
    (hn : 38950080 ≤ n) (hu : n ≤ 1000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ (39 / 40 : ℝ) := by
  have ht : n ≤ 10 ^ 12 := hu.trans (by norm_num)
  have hL := centered_length_975_ge_common hn ht
  have hw := centered_width_975 (n := n) (by exact_mod_cast hn) (by exact_mod_cast ht)
  have hw' : 15 ≤ (n : ℝ) ^ (39 / 40 : ℝ) := by
    linarith only [hw, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  by_cases h3 : n ≤ 100000000
  · exact centered_975_le_100000000 hn h3 he
  · by_cases h4 : n ≤ 316227766
    · exact centered_of_rung4 (by omega) h4 he (by norm_num) hw' (by omega)
    · exact centered_of_rung5 (by omega) hu he (by norm_num) hw' (by omega)

theorem centered_92_234000000_to_316227766 {n : ℕ}
    (hn : 234000000 ≤ n) (hu : n ≤ 316227766) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ (23 / 25 : ℝ) := by
  have hwidth : (15 + 6 * (8333331 : ℝ)) ≤ (n : ℝ) ^ (23 / 25 : ℝ) :=
    centered_width_of_nat_power hn (by norm_num1)
  exact centered_of_rung4 (by omega) hu he (by norm_num)
    (by linarith only [hwidth]) (centered_length_of_width hwidth)

theorem centered_92_817000000_to_1000000000 {n : ℕ}
    (hn : 817000000 ≤ n) (hu : n ≤ 1000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ (23 / 25 : ℝ) := by
  have hwidth : (15 + 6 * (26352311 : ℝ)) ≤ (n : ℝ) ^ (23 / 25 : ℝ) :=
    centered_width_of_nat_power hn (by norm_num1)
  exact centered_of_rung5 (by omega) hu he (by norm_num)
    (by linarith only [hwidth]) (centered_length_of_width hwidth)

end Goldbach.MidpointSift
