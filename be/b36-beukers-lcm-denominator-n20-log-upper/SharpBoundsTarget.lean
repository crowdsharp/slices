import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Beukers Denominator Growth Ratio max_{1≤n≤20} log(lcm(1, …, n)) / n ≤ C (`max_{1 <= n <= 20} log(lcm(1, ..., n)) / n <= C  (1.013982... at n = 19)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n ∧ n ≤ 20 → Real.log (((Finset.Icc 1 n).lcm id : ℕ) : ℝ) ≤ C * (n : ℝ)

end SharpBounds

namespace SharpBounds

private theorem logCertificate (x t q : ℝ) (hx : 0 < x) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hTaylor : q ≤ ∑ j ∈ Finset.range 16, (t/32)^j/(Nat.factorial j:ℝ))
    (hPower : x ≤ q^32) : Real.log x ≤ t := by
  apply (Real.log_le_iff_le_exp hx).mpr
  refine hPower.trans ((pow_le_pow_left₀ hq
    (hTaylor.trans (Real.sum_le_exp_of_nonneg (show 0 ≤ t/32 by positivity) 16)) 32).trans_eq ?_)
  rw [← Real.exp_nat_mul]
  norm_num
  <;> ring_nf

theorem target_bound : target_pred (1013982016556/1000000000000 : ℝ) := by
  rintro n ⟨hn₁,hn₂⟩
  interval_cases n

  · have hL : (Finset.Icc 1 1).lcm id = 1 := by decide +kernel
    rw [hL]
    refine logCertificate ((1:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((1:ℕ):ℝ))
      (1032194313919920/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 2).lcm id = 2 := by decide +kernel
    rw [hL]
    refine logCertificate ((2:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((2:ℕ):ℝ))
      (1065425101688614/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 3).lcm id = 6 := by decide +kernel
    rw [hL]
    refine logCertificate ((6:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((3:ℕ):ℝ))
      (1099725731870540/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 4).lcm id = 12 := by decide +kernel
    rw [hL]
    refine logCertificate ((12:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((4:ℕ):ℝ))
      (1135130647308194/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 5).lcm id = 60 := by decide +kernel
    rw [hL]
    refine logCertificate ((60:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((5:ℕ):ℝ))
      (1171675399707756/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 6).lcm id = 60 := by decide +kernel
    rw [hL]
    refine logCertificate ((60:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((6:ℕ):ℝ))
      (1209396685338196/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 7).lcm id = 420 := by decide +kernel
    rw [hL]
    refine logCertificate ((420:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((7:ℕ):ℝ))
      (1248332381879684/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 8).lcm id = 840 := by decide +kernel
    rw [hL]
    refine logCertificate ((840:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((8:ℕ):ℝ))
      (1288521586458321/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 9).lcm id = 2520 := by decide +kernel
    rw [hL]
    refine logCertificate ((2520:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((9:ℕ):ℝ))
      (1330004654905353/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 10).lcm id = 2520 := by decide +kernel
    rw [hL]
    refine logCertificate ((2520:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((10:ℕ):ℝ))
      (1372823242280331/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 11).lcm id = 27720 := by decide +kernel
    rw [hL]
    refine logCertificate ((27720:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((11:ℕ):ℝ))
      (1417020344698867/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 12).lcm id = 27720 := by decide +kernel
    rw [hL]
    refine logCertificate ((27720:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((12:ℕ):ℝ))
      (1462640342507015/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 13).lcm id = 360360 := by decide +kernel
    rw [hL]
    refine logCertificate ((360360:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((13:ℕ):ℝ))
      (1509729044845626/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 14).lcm id = 360360 := by decide +kernel
    rw [hL]
    refine logCertificate ((360360:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((14:ℕ):ℝ))
      (1558333735649407/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 15).lcm id = 360360 := by decide +kernel
    rw [hL]
    refine logCertificate ((360360:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((15:ℕ):ℝ))
      (1608503221126906/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 16).lcm id = 720720 := by decide +kernel
    rw [hL]
    refine logCertificate ((720720:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((16:ℕ):ℝ))
      (1660287878769068/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 17).lcm id = 12252240 := by decide +kernel
    rw [hL]
    refine logCertificate ((12252240:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((17:ℕ):ℝ))
      (1713739707935598/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 18).lcm id = 12252240 := by decide +kernel
    rw [hL]
    refine logCertificate ((12252240:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((18:ℕ):ℝ))
      (1768912382069908/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 19).lcm id = 232792560 := by decide +kernel
    rw [hL]
    refine logCertificate ((232792560:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((19:ℕ):ℝ))
      (1825861302595101/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

  · have hL : (Finset.Icc 1 20).lcm id = 232792560 := by decide +kernel
    rw [hL]
    refine logCertificate ((232792560:ℕ):ℝ) ((1013982016556/1000000000000:ℝ)*((20:ℕ):ℝ))
      (1884643654545082/1000000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
