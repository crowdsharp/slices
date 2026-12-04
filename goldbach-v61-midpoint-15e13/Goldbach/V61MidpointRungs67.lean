import Goldbach.V61MidpointRung3Extended
import Goldbach.Rung6DeletedScore
import Goldbach.Rung7DeletedScore

noncomputable section
namespace Goldbach.MidpointSift
open ArithmeticSupports SelbergCounting SourcePower

private theorem centered_of_rung6 {n : ℕ} {θ : ℝ}
    (hn : 1 ≤ n) (hu : n ≤ 3162277660) (he : Even n) (hθ : θ ≤ 1)
    (hwidth : 15 ≤ (n : ℝ) ^ θ) (hL : 83333331 ≤ centeredLength n θ) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ θ := by
  have htop : (n : ℝ) ≤ Rung6.sourceTop :=
    (show (n : ℝ) ≤ 3162277660 by exact_mod_cast hu).trans (by norm_num [Rung6.sourceTop])
  have hlen : (0 : ℝ) < centeredLength n θ := by
    exact_mod_cast (show 0 < centeredLength n θ by omega)
  exact centered_witness_of_rung hn he hθ hwidth hlen (rate := 7 / 40)
    (fun p hp => (Rung6.primes_valid p hp).2) (by norm_num)
    (Rung6.Budget.computed_joint_count_lower n 1
      (midpointStart n ⌊(n : ℝ) ^ θ / 2⌋₊) (centeredLength n θ)
      (by omega) htop (Or.inl rfl) hL)

private theorem centered_of_rung7 {n : ℕ} {θ : ℝ}
    (hn : 1 ≤ n) (hu : n ≤ 10000000000) (he : Even n) (hθ : θ ≤ 1)
    (hwidth : 15 ≤ (n : ℝ) ^ θ) (hL : 263523136 ≤ centeredLength n θ) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ θ := by
  have htop : (n : ℝ) ≤ Rung7.sourceTop :=
    (show (n : ℝ) ≤ 10000000000 by exact_mod_cast hu).trans (by norm_num [Rung7.sourceTop])
  have hlen : (0 : ℝ) < centeredLength n θ := by
    exact_mod_cast (show 0 < centeredLength n θ by omega)
  exact centered_witness_of_rung hn he hθ hwidth hlen (rate := 7 / 1000)
    (fun p hp => (Rung7.primes_valid p hp).2) (by norm_num)
    (Rung7.Budget.computed_joint_count_lower n 1
      (midpointStart n ⌊(n : ℝ) ^ θ / 2⌋₊) (centeredLength n θ)
      (by omega) htop (Or.inl rfl) hL)

/-- Checked finite midpoint coverage through the top of historical Rung 7. -/
theorem centered_975_le_10000000000 {n : ℕ}
    (hn : 38950080 ≤ n) (hu : n ≤ 10000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ (39 / 40 : ℝ) := by
  have ht : n ≤ 10 ^ 12 := hu.trans (by norm_num)
  have hL := centered_length_975_ge_common hn ht
  have hw := centered_width_975 (n := n) (by exact_mod_cast hn) (by exact_mod_cast ht)
  have hw' : 15 ≤ (n : ℝ) ^ (39 / 40 : ℝ) := by
    linarith only [hw, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  by_cases h5 : n ≤ 1000000000
  · exact centered_975_le_1000000000 hn h5 he
  · by_cases h6 : n ≤ 3162277660
    · exact centered_of_rung6 (by omega) h6 he (by norm_num) hw' (by omega)
    · exact centered_of_rung7 (by omega) hu he (by norm_num) hw' (by omega)

theorem centered_92_2854000000_to_3162277660 {n : ℕ}
    (hn : 2854000000 ≤ n) (hu : n ≤ 3162277660) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ (23 / 25 : ℝ) := by
  have hwidth : (15 + 6 * (83333331 : ℝ)) ≤ (n : ℝ) ^ (23 / 25 : ℝ) :=
    centered_width_of_nat_power hn (by norm_num1)
  exact centered_of_rung6 (by omega) hu he (by norm_num)
    (by linarith only [hwidth]) (centered_length_of_width hwidth)

theorem centered_92_9975000000_to_10000000000 {n : ℕ}
    (hn : 9975000000 ≤ n) (hu : n ≤ 10000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ (23 / 25 : ℝ) := by
  have hwidth : (15 + 6 * (263523136 : ℝ)) ≤ (n : ℝ) ^ (23 / 25 : ℝ) :=
    centered_width_of_nat_power hn (by norm_num1)
  exact centered_of_rung7 (by omega) hu he (by norm_num)
    (by linarith only [hwidth]) (centered_length_of_width hwidth)

end Goldbach.MidpointSift
