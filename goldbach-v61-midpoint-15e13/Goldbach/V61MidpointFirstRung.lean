import Goldbach.V61MidpointCenteredCount
import Goldbach.Rung3DeletedScore

noncomputable section
namespace Goldbach.MidpointSift
open ArithmeticSupports SelbergCounting SourcePower

/-- Transfer a positive rung estimate on the actual centered window to a witness. -/
theorem centered_witness_of_rung {n : ℕ} {θ : ℝ} {P : Finset ℕ} {rate : ℝ}
    (hn : 1 ≤ n) (he : Even n) (hθ : θ ≤ 1) (hwidth : 15 ≤ (n : ℝ) ^ θ)
    (hLen : (0 : ℝ) < centeredLength n θ)
    (hP : ∀ p ∈ P, 5 ≤ p) (hrate : 0 < rate)
    (count :
      let r := midpointStart n ⌊(n : ℝ) ^ θ / 2⌋₊
      let L := centeredLength n θ
      (∀ t < L, 1 * (6 * t + r) ≤ n) →
      (∀ t < L, 0 < 6 * t + r) →
      (∀ t < L, 0 < n - 1 * (6 * t + r)) →
      (∀ t < L, ((6 * t + r) * (n - 1 * (6 * t + r))).Coprime 6) →
      rate * ((L : ℝ) * goldbachDensity n P) ≤ (cleanJointCount n 1 6 r L P 5 3 3 : ℝ)) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ θ := by
  let Y := ⌊(n : ℝ) ^ θ / 2⌋₊
  let r := midpointStart n Y
  let L := centeredLength n θ
  have hparam := centered_window_parameters hn hθ hwidth
  have hgeom (t : ℕ) (ht : t < L) := centered_progression he hparam.1 hparam.2.2 ht
  have hwindow : ∀ t < L, 1 * (6 * t + r) ≤ n := by
    intro t ht
    rw [one_mul]
    have h := (hgeom t ht).2.2.1
    change (6 * t + r) + (n - (6 * t + r)) = n at h
    omega
  have hleft : ∀ t < L, 0 < 6 * t + r :=
    fun t ht => Nat.zero_lt_one.trans (hgeom t ht).1
  have hright : ∀ t < L, 0 < n - 1 * (6 * t + r) := by
    intro t ht
    rw [one_mul]
    exact Nat.zero_lt_one.trans (hgeom t ht).2.1
  have hcop : ∀ t < L, ((6 * t + r) * (n - 1 * (6 * t + r))).Coprime 6 := by
    intro t ht
    rw [one_mul]
    exact (hgeom t ht).2.2.2.2
  have hden := goldbachDensity_pos n hP
  have hcount := lt_of_lt_of_le (mul_pos hrate (mul_pos hLen hden)) (count hwindow hleft hright hcop)
  exact centered_witness_of_clean_count hn he hθ hwidth le_rfl (by exact_mod_cast hcount)

private theorem first_rung_centered {n : ℕ} {θ : ℝ}
    (hn : 1 ≤ n) (he : Even n) (hθ : θ ≤ 1) (hwidth : 15 ≤ (n : ℝ) ^ θ)
    (hL : 2635229 ≤ centeredLength n θ) (hu : n ≤ 100000000) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ θ := by
  have hn0 : 0 < n := by omega
  have hU : (n : ℝ) ≤ Rung3.sourceTop := by
    have hh : (n : ℝ) ≤ 100000000 := by exact_mod_cast hu
    exact hh.trans (by norm_num [Rung3.sourceTop])
  have hlen : (0 : ℝ) < centeredLength n θ := by
    exact_mod_cast (show 0 < centeredLength n θ by omega)
  exact centered_witness_of_rung hn he hθ hwidth hlen (rate := 229 / 1000)
    (fun p hp => (Rung3.primes_valid p hp).2) (by norm_num)
    (Rung3.Budget.computed_joint_count_lower n 1
      (midpointStart n ⌊(n : ℝ) ^ θ / 2⌋₊) (centeredLength n θ) hn0 hU (Or.inl rfl) hL)

/-- The first recovered integer-DP rung gives centered witnesses at exponent
0.975 from the end of the finite scan through 100,000,000. -/
theorem centered_975_le_100000000 {n : ℕ} (hn : 38950080 ≤ n) (hu : n ≤ 100000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ (39 / 40 : ℝ) := by
  have ht : n ≤ 10 ^ 12 := hu.trans (by norm_num)
  have hL := centered_length_975_ge_common hn ht
  have hwidth := centered_width_975 (n := n) (by exact_mod_cast hn) (by exact_mod_cast ht)
  exact first_rung_centered (by omega) he (by norm_num)
    (by linarith only [hwidth, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by omega) hu

/-- This same rung also gives the stricter 0.92 window on its upper subrange. -/
theorem centered_92_67000000_to_100000000 {n : ℕ}
    (hn : 67000000 ≤ n) (hu : n ≤ 100000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ (23 / 25 : ℝ) := by
  let a : ℝ := 6 * 2635229 + 15
  have ha : 0 ≤ a := by norm_num [a]
  have hnR : (67000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : a ^ (25 : ℕ) ≤ (n : ℝ) ^ (23 : ℕ) :=
    (by norm_num [a] : a ^ (25 : ℕ) ≤ (67000000 : ℝ) ^ (23 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num) hnR _)
  have hr := Real.rpow_le_rpow (pow_nonneg ha _) hpow (by norm_num : (0 : ℝ) ≤ 1 / 25)
  have hleft : (a ^ (25 : ℕ)) ^ (1 / 25 : ℝ) = a := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.pow_rpow_inv_natCast ha (by decide : (25 : ℕ) ≠ 0)
  have hright : (((n : ℝ) ^ (23 : ℕ)) ^ (1 / 25 : ℝ)) = (n : ℝ) ^ (23 / 25 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  rw [hleft, hright] at hr
  have hwidth : (15 : ℝ) ≤ (n : ℝ) ^ (23 / 25 : ℝ) := by
    dsimp [a] at hr
    linarith only [hr]
  have hL : 2635229 ≤ centeredLength n (23 / 25) := by
    apply (Nat.le_floor_iff (by linarith only [hwidth] :
      0 ≤ ((n : ℝ) ^ (23 / 25 : ℝ) - 15) / 6)).mpr
    dsimp [a] at hr
    linarith only [hr]
  exact first_rung_centered (by omega) he (by norm_num) hwidth hL hu

end Goldbach.MidpointSift

