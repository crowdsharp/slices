import ZetaFiveIrrationalDag.Specs
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace ZetaFiveIrrationalDag.ZetaFiveFourthPowerTailEnvelopeWitness


theorem zeta5_tail_env_ok : ZetaFiveIrrationalDag.Specs.ZetaFiveFourthPowerTailEnvelopeWitnessSpec := by
  intro N hN
  let f (n : ℕ) : ℝ := 1 / (((n + 1 : ℕ) : ℝ) ^ 5)
  let H (n : ℕ) : ℝ := 1 / (4 * (n : ℝ) ^ 4)
  have hs : Summable f :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide))
  let tail (j : ℕ) := f (j + N)
  have ht : Summable tail := (summable_nat_add_iff N).2 hs
  have hre : ZetaFiveIrrationalDag.Specs.zetaFiveReal - (∑ n ∈ Finset.range N, f n) = ∑' j, tail j := by
    have he := hs.sum_add_tsum_nat_add N
    change (∑ n ∈ Finset.range N, f n) + (∑' j, tail j) =
      ZetaFiveIrrationalDag.Specs.zetaFiveReal at he
    linarith only [he]
  have hnon (j : ℕ) : 0 ≤ tail j := by dsimp [tail, f]; positivity
  have hstep (m : ℕ) (hm : 1 ≤ m) : f m ≤ H m - H (m + 1) := by
    let x : ℝ := m
    have hx : 0 < x := by
      change 0 < (m : ℝ)
      exact_mod_cast (show 0 < m by omega)
    have hxp : 0 < x + 1 := by positivity
    have h : 1 / (4 * x ^ 4) - 1 / (4 * (x + 1) ^ 4) - 1 / (x + 1) ^ 5 =
        (10 * x ^ 3 + 10 * x ^ 2 + 5 * x + 1) / (4 * x ^ 4 * (x + 1) ^ 5) := by
      field_simp; ring
    have hnum : 0 ≤ (10 * x ^ 3 + 10 * x ^ 2 + 5 * x + 1) / (4 * x ^ 4 * (x + 1) ^ 5) := by positivity
    simp only [f, H, Nat.cast_add, Nat.cast_one, ← show x = (m : ℝ) from rfl]
    linarith only [h, hnum]
  have hfinite (k : ℕ) : (∑ j ∈ Finset.range k, tail j) ≤ H N - H (k + N) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h := hstep (k + N) (by omega)
      change tail k ≤ H (k + N) - H (k + N + 1) at h
      rw [show k + 1 + N = k + N + 1 by omega]
      linarith only [ih, h]
  change 0 < ZetaFiveIrrationalDag.Specs.zetaFiveReal - (∑ n ∈ Finset.range N, f n) ∧
    ZetaFiveIrrationalDag.Specs.zetaFiveReal - (∑ n ∈ Finset.range N, f n) ≤ H N
  rw [hre]
  constructor
  · have hlow := ht.sum_le_tsum ({0} : Finset ℕ) (fun i _ => hnon i)
    rw [Finset.sum_singleton] at hlow
    exact lt_of_lt_of_le (by dsimp [tail, f]; positivity) hlow
  · refine Real.tsum_le_of_sum_range_le hnon fun k => (hfinite k).trans ?_
    exact sub_le_self _ (by dsimp [H]; positivity)

end ZetaFiveIrrationalDag.ZetaFiveFourthPowerTailEnvelopeWitness
