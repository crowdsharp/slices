import NthPrimeDag.Specs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace NthPrimeDag.ReductionGate
open NthPrimeDag.Specs

private theorem log_scale8 {x : ℝ} (hx : 0 < x) :
    Real.log x = 3 * Real.log 2 + Real.log (x / 8) := by
  calc
    Real.log x = Real.log ((2 : ℝ) ^ 3 * (x / 8)) := by ring_nf
    _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num

private theorem log_constants :
    (51 / 5 : ℝ) < Real.log 32001 ∧ (23 / 10 : ℝ) < Real.log (51 / 5) ∧
      (251 / 100 : ℝ) < Real.log 13 ∧ Real.log 13 < 3 := by
  have hbase : Real.log ((9 / 10 : ℝ) * 2 ^ 15) ≤ Real.log 32001 :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hbase
  have hsmall := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 9 / 10 by norm_num)
  have hx := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 11 / 40 by norm_num)
  have hy := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 5 / 8 by norm_num)
  have hhi := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 13 / 8 by norm_num)
  have hx' : (22 / 91 : ℝ) ≤ Real.log ((51 / 5) / 8) := by
    norm_num at hx ⊢
    exact hx
  have hy' : (10 / 21 : ℝ) ≤ Real.log (13 / 8) := by
    norm_num at hy ⊢
    exact hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [Real.log_two_gt_d9]
  · rw [log_scale8 (by norm_num)]
    linarith [Real.log_two_gt_d9]
  · rw [log_scale8 (by norm_num)]
    linarith [Real.log_two_gt_d9]
  · rw [log_scale8 (by norm_num)]
    linarith [Real.log_two_lt_d9]

private theorem log_ratio_bounds {L A : ℝ} (hL : 0 < L) (hA : 0 < A) :
    A - L ≤ Real.log (A / L) * A ∧ Real.log (A / L) * L ≤ A - L := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hA hL)
  rw [inv_div] at h
  have h₁ := (le_div_iff₀ hL).mp (Real.log_le_sub_one_of_pos (div_pos hA hL) |>.trans_eq
    (show A / L - 1 = (A - L) / L by rw [sub_div, div_self hL.ne']))
  refine ⟨?_, h₁⟩
  apply (div_le_iff₀ hA).mp
  rwa [sub_div, div_self hA.ne']

private theorem upperFactor {L : ℝ} (hL : (51 / 5 : ℝ) ≤ L)
    (hM : (23 / 10 : ℝ) ≤ Real.log L) :
    let A := L + Real.log L
    let y := L + Real.log A
    0 < y ∧ y ^ 2 < A * (y + 1) := by
  dsimp only
  let A := L + Real.log L
  change 0 < L + Real.log A ∧ (L + Real.log A) ^ 2 < A * (L + Real.log A + 1)
  let d := Real.log (A / L)
  have hL₀ : 0 < L := by linarith
  have hA : 1 < A := by dsimp [A]; linarith
  have hd0 : 0 ≤ d := Real.log_nonneg ((le_div_iff₀ hL₀).2 (by dsimp [A]; linarith))
  have hsplit : L + Real.log A = A + d := by
    rw [show d = Real.log A - Real.log L from Real.log_div (by linarith) hL₀.ne']
    dsimp [A]; ring
  have hMhalf : Real.log L ≤ L / 2 := by
    have hlog := Real.log_le_sub_one_of_pos (show 0 < L / 2 by linarith)
    rw [Real.log_div hL₀.ne' (by norm_num)] at hlog
    linarith [Real.log_two_lt_d9]
  have hdh : d ≤ 1 / 2 := by
    have h := (log_ratio_bounds hL₀ (show 0 < A by linarith)).2
    by_contra! hdgt
    have hstrict := mul_lt_mul_of_pos_right hdgt hL₀
    change (1 / 2 : ℝ) * L < Real.log (A / L) * L at hstrict
    dsimp [A] at h hstrict
    linarith
  rw [hsplit]
  constructor
  · linarith
  · have hmul := mul_le_mul_of_nonneg_right hdh (show 0 ≤ A + d by linarith)
    nlinarith

private theorem lowerFactor {L : ℝ} (hL : (51 / 5 : ℝ) ≤ L)
    (hM : (23 / 10 : ℝ) ≤ Real.log L) :
    let A := L + Real.log L - 1
    let y := L + Real.log A
    0 < y ∧ A * (y ^ 2 + y + 251 / 100) < y ^ 3 := by
  dsimp only
  let A := L + Real.log L - 1
  let d := Real.log (A / L)
  let y := L + Real.log A
  change 0 < y ∧ A * (y ^ 2 + y + 251 / 100) < y ^ 3
  have hL₀ : 0 < L := by linarith
  have hA : 0 < A := by dsimp [A]; linarith
  have hd : 0 ≤ d := Real.log_nonneg ((le_div_iff₀ hL₀).2 (by dsimp [A]; linarith))
  have hsplit : y = A + 1 + d := by
    rw [show d = Real.log A - Real.log L from Real.log_div hA.ne' hL₀.ne']
    dsimp [y, A]; ring
  have hyA : A + 1 ≤ y := by linarith
  have hy : 0 < y := by linarith
  have hda := (log_ratio_bounds hL₀ hA).1
  refine ⟨hy, ?_⟩
  suffices h : (251 / 100 : ℝ) * A < (d * y + 1 + d) * y by
    calc
      A * (y ^ 2 + y + 251 / 100) < A * (y ^ 2 + y) + (d * y + 1 + d) * y := by linarith
      _ = y ^ 3 := by rw [hsplit]; ring
  by_cases hLhi : L ≤ 13
  · have hMhi : Real.log L < 3 :=
      (Real.log_le_log hL₀ hLhi).trans_lt log_constants.2.2.2
    have hAhi : A ≤ 15 := by dsimp [A]; linarith
    have hdlo : (13 / 150 : ℝ) ≤ d := by
      have hh := mul_le_mul_of_nonneg_left hAhi hd
      dsimp [A] at hda
      linarith
    have hdy := mul_le_mul_of_nonneg_left hyA hd
    have hcoef : (12 / 5 : ℝ) ≤ d * y + 1 + d := by
      dsimp [A] at hda
      linarith
    have hfinal := mul_le_mul_of_nonneg_right hcoef hy.le
    linarith
  · have hMlo : (251 / 100 : ℝ) ≤ Real.log L :=
      log_constants.2.2.1.le.trans (Real.log_le_log (by norm_num) (le_of_not_ge hLhi))
    have hdy := mul_le_mul_of_nonneg_left (show A ≤ y by linarith) hd
    have hcoef : (251 / 100 : ℝ) ≤ d * y + 1 + d := by
      dsimp [A] at hda
      linarith
    have hfinal := mul_le_mul_of_nonneg_right hcoef hy.le
    linarith

set_option maxHeartbeats 1500000 in
theorem reduction_gate_ok : ReductionGateSpec := by
  unfold ReductionGateSpec ApexTargetSpec
  intro api low middle tail n hn
  by_cases hn₁ : n ≤ 16000
  · exact low n hn hn₁
  by_cases hn₂ : n ≤ 32000
  · exact middle n (by omega) hn₂
  let z : ℝ := n
  let L := Real.log z
  let M := Real.log L
  have hz : (32001 : ℝ) ≤ z := by
    change (32001 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 32001 ≤ n by omega)
  have hz₀ : 0 < z := by linarith
  have hL : (51 / 5 : ℝ) ≤ L :=
    log_constants.1.le.trans (Real.log_le_log (by norm_num) hz)
  have hM : (23 / 10 : ℝ) ≤ M :=
    log_constants.2.1.le.trans (Real.log_le_log (by norm_num) hL)
  constructor
  · let A := L + M - 1
    let y := L + Real.log A
    have hA : (23 / 2 : ℝ) ≤ A := by dsimp [A]; linarith
    have hx : (355991 : ℝ) ≤ z * A := by
      have hm := mul_le_mul hz hA (by norm_num : (0 : ℝ) ≤ 23 / 2) hz₀.le
      linarith
    have hlog : Real.log (z * A) = y := Real.log_mul hz₀.ne' (by linarith)
    obtain ⟨hy, hpoly⟩ := lowerFactor hL hM
    change 0 < y at hy
    change A * (y ^ 2 + y + 251 / 100) < y ^ 3 at hpoly
    have hineq : (z * A / y) * (1 + 1 / y + (251 / 100 : ℝ) / y ^ 2) < z := by
      have hh := (div_lt_iff₀ (pow_pos hy 3)).2 (mul_lt_mul_of_pos_left hpoly hz₀)
      convert hh using 1 <;> field_simp [hy.ne'] <;> ring
    have hpi := (tail (z * A) hx).2
    rw [hlog] at hpi
    have hcount : piNat ⌊z * A⌋₊ < n := by
      have ht := hpi.trans_lt hineq
      change (piNat ⌊z * A⌋₊ : ℝ) < (n : ℝ) at ht
      exact_mod_cast ht
    have hprime := (api n ⌊z * A⌋₊ (by omega)).1.mp hcount
    have hfloor : z * A < (⌊z * A⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hcast : (⌊z * A⌋₊ : ℝ) + 1 ≤ (nthPrime1 n : ℝ) := by exact_mod_cast hprime
    exact hfloor.trans_le hcast
  · let A := L + M
    let y := L + Real.log A
    have hA : (23 / 2 : ℝ) ≤ A := by dsimp [A]; linarith
    have hx : (355991 : ℝ) ≤ z * A := by
      have hm := mul_le_mul hz hA (by norm_num : (0 : ℝ) ≤ 23 / 2) hz₀.le
      linarith
    have hlog : Real.log (z * A) = y := Real.log_mul hz₀.ne' (by linarith)
    obtain ⟨hy, hpoly⟩ := upperFactor hL hM
    change 0 < y at hy
    change y ^ 2 < A * (y + 1) at hpoly
    have hineq : z < (z * A / y) * (1 + 1 / y) := by
      have hh := (lt_div_iff₀ (pow_pos hy 2)).2 (mul_lt_mul_of_pos_left hpoly hz₀)
      convert hh using 1 <;> field_simp [hy.ne'] <;> ring
    have hpi := (tail (z * A) hx).1
    rw [hlog] at hpi
    have hcount : n < piNat ⌊z * A⌋₊ := by
      have ht := hineq.trans_le hpi
      change (n : ℝ) < (piNat ⌊z * A⌋₊ : ℝ) at ht
      exact_mod_cast ht
    have hprime := (api (n + 1) ⌊z * A⌋₊ (by omega)).2.mp hcount
    have hstrict : nthPrime1 n < nthPrime1 (n + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    have hcast : (nthPrime1 n : ℝ) < (⌊z * A⌋₊ : ℝ) := by
      exact_mod_cast hstrict.trans_le hprime
    exact hcast.trans_le (Nat.floor_le (by linarith))

#print axioms reduction_gate_ok
end NthPrimeDag.ReductionGate
