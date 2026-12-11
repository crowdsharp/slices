import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Berend–Tassa Bell Number Upper Bound (Dobinski form):
    for all `n ≥ 1`, `∑' k, k^n / (e · k!) ≤ (C · n / log(n + 1))^n` (sharp `C = 0.792`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (∑' k : ℕ, ((k : ℝ) ^ n) / (Real.exp 1 * (Nat.factorial k : ℝ))) ≤
      (C * (n : ℝ) / Real.log ((n : ℝ) + 1)) ^ n

end SharpBounds

namespace SharpBounds

private theorem expHasSum (x : ℝ) :
    HasSum (fun k : ℕ => x^k / (Nat.factorial k : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [NormedSpace.expSeries_apply_eq_div] using
    (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) x)

private theorem descendingHasSum (j : ℕ) :
    HasSum (fun k : ℕ => (k.descFactorial j : ℝ) /
      (Real.exp 1 * (Nat.factorial k : ℝ))) 1 := by
  rw [← hasSum_nat_add_iff' j]
  have hzero :
      (∑ k ∈ Finset.range j, (k.descFactorial j : ℝ) /
        (Real.exp 1 * (Nat.factorial k : ℝ))) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hk), Nat.cast_zero, zero_div]
  rw [hzero,sub_zero]
  have hs := (expHasSum 1).mul_left (Real.exp 1)⁻¹
  rw [inv_mul_cancel₀ (Real.exp_ne_zero 1)] at hs
  convert hs using 1
  funext k
  have hd := Nat.factorial_mul_descFactorial (show j ≤ k+j by omega)
  rw [show k+j-j=k by omega] at hd
  have hdR : (Nat.factorial k : ℝ) * ((k+j).descFactorial j : ℝ) =
      (Nat.factorial (k+j) : ℝ) := by exact_mod_cast hd
  rw [← hdR]
  simp only [one_pow]
  have h₁ : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  have h₂ : ((k+j).descFactorial j : ℝ) ≠ 0 := by
    intro hz
    have hz' : (k+j).descFactorial j = 0 := by exact_mod_cast hz
    have := Nat.descFactorial_eq_zero_iff_lt.mp hz'
    omega
  field_simp [Real.exp_ne_zero,h₁,h₂]
  <;> ring

/- @donor: dobinski-stirling-exact-sum | Dobinski's infinite Bell sum equals the finite sum of Stirling numbers of the second kind. -/
private theorem dobinski (n : ℕ) :
    (∑' k : ℕ, (k:ℝ)^n / (Real.exp 1 * (Nat.factorial k : ℝ))) =
      ((∑ j ∈ Finset.range (n+1), Nat.stirlingSecond n j : ℕ) : ℝ) := by
  apply HasSum.tsum_eq
  have hs := hasSum_sum (s := Finset.range (n+1))
    (fun j _ => (descendingHasSum j).mul_left (Nat.stirlingSecond n j : ℝ))
  simpa only [mul_one, Nat.cast_sum, ← mul_div_assoc, ← Finset.sum_div,
    ← Nat.cast_mul, ← Nat.cast_sum, ← Nat.pow_eq_sum_stirlingSecond_mul_descFactorial,
    Nat.cast_pow] using hs
/- @end_donor -/

private theorem logOfTaylor (x t : ℝ) (hx : 0 < x) (ht : 0 ≤ t)
    (h : x ≤ (∑ i ∈ Finset.range 13, (t/4)^i / (Nat.factorial i : ℝ))^4) :
    Real.log x ≤ t := by
  apply (Real.log_le_iff_le_exp hx).mpr
  refine h.trans ((pow_le_pow_left₀ (by positivity)
    (Real.sum_le_exp_of_nonneg (show 0 ≤ t/4 by positivity) 13) 4).trans_eq ?_)
  rw [← Real.exp_nat_mul]
  norm_num
  <;> ring_nf

private theorem smallStep (n B : ℕ) (r : ℝ) (hn : 1 ≤ n)
    (hB : (∑ j ∈ Finset.range (n+1), Nat.stirlingSecond n j) = B)
    (hLog : Real.log ((n:ℝ)+1) ≤ r) (hr : 0 < r)
    (hRat : (B : ℝ) ≤ ((7918392971/10000000000:ℝ)*(n:ℝ)/r)^n) :
    (∑' k : ℕ, (k:ℝ)^n / (Real.exp 1 * (Nat.factorial k : ℝ))) ≤
      ((7918392971/10000000000:ℝ)*(n:ℝ)/Real.log ((n:ℝ)+1))^n := by
  rw [dobinski,hB]
  apply hRat.trans
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by exact_mod_cast (show 1 < n+1 by omega))) hLog

private theorem exponentialMomentBound (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    (∑' k : ℕ, (k:ℝ)^n / (Real.exp 1 * (Nat.factorial k : ℝ))) ≤
      ((n:ℝ)/t * Real.exp ((Real.exp t-1)/(n:ℝ)-1))^n := by
  let a : ℝ := (n:ℝ)/t / Real.exp 1
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; positivity
  have hw (k : ℕ) : (k:ℝ)^n ≤ a^n * (Real.exp t)^k := by
    have h := Real.add_one_le_exp (t*(k:ℝ)/(n:ℝ)-1)
    have hk : (k:ℝ) ≤ (n:ℝ)/t * Real.exp (t*(k:ℝ)/(n:ℝ)-1) := by
      calc
        _ = (n:ℝ)/t * (1+(t*(k:ℝ)/(n:ℝ)-1)) := by
          field_simp [ht.ne',hnR.ne']
          <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [add_comm] using h) (by positivity)
    calc
      _ ≤ ((n:ℝ)/t * Real.exp (t*(k:ℝ)/(n:ℝ)-1))^n :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hk _
      _ = _ := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have he : (n:ℝ)*(t*(k:ℝ)/(n:ℝ)-1) = (k:ℝ)*t - (n:ℝ) := by
          field_simp [hnR.ne']
          <;> ring
        rw [he,Real.exp_sub,Real.exp_nat_mul,show Real.exp (n:ℝ) = (Real.exp 1)^n by
          rw [← Real.exp_nat_mul,mul_one]]
        dsimp [a]
        rw [div_pow]
        ring
  have hm := (expHasSum (Real.exp t)).mul_left (a^n / Real.exp 1)
  have hterm (k : ℕ) : (k:ℝ)^n / (Real.exp 1 * (Nat.factorial k : ℝ)) ≤
      (a^n / Real.exp 1) * ((Real.exp t)^k / (Nat.factorial k : ℝ)) := by
    calc
      _ ≤ (a^n * (Real.exp t)^k) / (Real.exp 1 * (Nat.factorial k : ℝ)) :=
        div_le_div_of_nonneg_right (hw k) (by positivity)
      _ = _ := by ring
  have hs := Summable.of_nonneg_of_le (fun k => by positivity) hterm hm.summable
  calc
    _ ≤ (a^n / Real.exp 1)*Real.exp (Real.exp t) := by
      rw [← hm.tsum_eq]
      exact hs.tsum_le_tsum hterm hm.summable
    _ = a^n * Real.exp (Real.exp t-1) := by rw [Real.exp_sub]; ring
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have he : (n:ℝ)*((Real.exp t-1)/(n:ℝ)-1) = Real.exp t - 1 - (n:ℝ) := by
        field_simp [hnR.ne']
        <;> ring
      rw [he, show Real.exp (Real.exp t-1-(n:ℝ)) =
        Real.exp (Real.exp t-1)/Real.exp (n:ℝ) from Real.exp_sub _ _,
        show Real.exp (n:ℝ) = (Real.exp 1)^n by
        rw [← Real.exp_nat_mul,mul_one]]
      dsimp [a]
      rw [div_pow]
      ring

private theorem largeBell (n : ℕ) (hn : 15 ≤ n) :
    (∑' k : ℕ, (k:ℝ)^n / (Real.exp 1 * (Nat.factorial k : ℝ))) ≤
      ((7918392971/10000000000:ℝ)*(n:ℝ)/Real.log ((n:ℝ)+1))^n := by
  let L := Real.log ((n:ℝ)+1)
  let z := Real.exp (L/3)
  let t := (2/3:ℝ)*L
  have hnR : (15:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have ht : 0 < t := by dsimp [t]; positivity
  have hz3 : z^3 = (n:ℝ)+1 := by
    dsimp [z]
    rw [← Real.exp_nat_mul]
    have he : (3:ℝ)*(L/3)=L := by ring
    norm_num only [Nat.cast_ofNat]
    rw [he,Real.exp_log (by linarith : 0 < (n:ℝ)+1)]
  have hz2 : z^2 = Real.exp t := by
    dsimp [z,t]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    <;> ring
  have hz : (5/2:ℝ) ≤ z := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [hz3]
    norm_num
    <;> linarith
  have hratio : (Real.exp t-1)/(n:ℝ) ≤ 14/39 := by
    apply (div_le_iff₀ hn0).mpr
    rw [← hz2, show (n:ℝ) = z^3-1 by linarith only [hz3]]
    have hp : 0 ≤ (z-1)*(z-5/2)*(14*z+10) := by
      apply mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hz))
      linarith
    nlinarith only [hp]
  have hconst : (3/2:ℝ)*Real.exp (-(25/39:ℝ)) ≤ 7918392971/10000000000 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm (7918392971/10000000000:ℝ)]
    have he := Real.sum_le_exp_of_nonneg (show 0 ≤ (25/39:ℝ) by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    linarith only [he]
  apply (exponentialMomentBound n (by omega) t ht).trans
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (n:ℝ)/t * Real.exp (-(25/39:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hratio])) (by positivity)
    _ = ((3/2:ℝ)*Real.exp (-(25/39:ℝ))) * (n:ℝ) / L := by
      dsimp [t]
      field_simp [hL.ne']
      <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hn0.le) hL.le

private theorem smallBell (n : ℕ) (hn : 1 ≤ n) (hn' : n < 15) :
    (∑' k : ℕ, (k:ℝ)^n / (Real.exp 1 * (Nat.factorial k : ℝ))) ≤
      ((7918392971/10000000000:ℝ)*(n:ℝ)/Real.log ((n:ℝ)+1))^n := by
  interval_cases n

  · apply smallStep 1 1 (6931472/10000000) (by decide) (by decide +kernel)
    · refine logOfTaylor (((1:ℕ):ℝ)+1) (6931472/10000000) (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num
    · norm_num

  · apply smallStep 2 2 (10986123/10000000) (by decide) (by decide +kernel)
    · refine logOfTaylor (((2:ℕ):ℝ)+1) (10986123/10000000) (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num
    · norm_num

  · apply smallStep 3 5 (13862944/10000000) (by decide) (by decide +kernel)
    · refine logOfTaylor (((3:ℕ):ℝ)+1) (13862944/10000000) (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num
    · norm_num

  · apply smallStep 4 15 (1609437912435/1000000000000) (by decide) (by decide +kernel)
    · refine logOfTaylor (((4:ℕ):ℝ)+1) (1609437912435/1000000000000) (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num
    · norm_num

  · apply smallStep 5 52 (17917595/10000000) (by decide) (by decide +kernel)
    · refine logOfTaylor (((5:ℕ):ℝ)+1) (17917595/10000000) (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num
    · norm_num

  · apply smallStep 6 203 (19459102/10000000) (by decide) (by decide +kernel)
    · refine logOfTaylor (((6:ℕ):ℝ)+1) (19459102/10000000) (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num
    · norm_num

  · apply smallStep 7 877 (20794416/10000000) (by decide) (by decide +kernel)
    · refine logOfTaylor (((7:ℕ):ℝ)+1) (20794416/10000000) (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num
    · norm_num

  · apply smallStep 8 4140 (21972246/10000000) (by decide) (by decide +kernel)
    · refine logOfTaylor (((8:ℕ):ℝ)+1) (21972246/10000000) (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num
    · norm_num

  · apply smallStep 9 21147 (23025851/10000000) (by decide) (by decide +kernel)
    · refine logOfTaylor (((9:ℕ):ℝ)+1) (23025851/10000000) (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num
    · norm_num

  · apply smallStep 10 115975 (23978953/10000000) (by decide) (by decide +kernel)
    · refine logOfTaylor (((10:ℕ):ℝ)+1) (23978953/10000000) (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num
    · norm_num

  · apply smallStep 11 678570 (24849067/10000000) (by decide) (by decide +kernel)
    · refine logOfTaylor (((11:ℕ):ℝ)+1) (24849067/10000000) (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num
    · norm_num

  · apply smallStep 12 4213597 (25649494/10000000) (by decide) (by decide +kernel)
    · refine logOfTaylor (((12:ℕ):ℝ)+1) (25649494/10000000) (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num
    · norm_num

  · apply smallStep 13 27644437 (26390574/10000000) (by decide) (by decide +kernel)
    · refine logOfTaylor (((13:ℕ):ℝ)+1) (26390574/10000000) (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num
    · norm_num

  · apply smallStep 14 190899322 (27080503/10000000) (by decide) (by decide +kernel)
    · refine logOfTaylor (((14:ℕ):ℝ)+1) (27080503/10000000) (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    · norm_num
    · norm_num

theorem target_bound : target_pred (7918392971/10000000000 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro n hn
  by_cases h : 15 ≤ n
  · exact largeBell n h
  · exact smallBell n hn (by omega)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
