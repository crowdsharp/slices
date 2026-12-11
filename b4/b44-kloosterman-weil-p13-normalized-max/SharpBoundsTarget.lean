/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kl/b44-kloosterman-weil-p13-normalized-max/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Normalized Kloosterman Peak max_{1≤a≤12} |S(a, 1; 13)| / (2√13) ≤ C (Strictly Inside Weil's Bound 1) (`max_{1 <= a <= 12} |sum_{x=1}^{12} cos(2*pi*(a*x + x^11 mod 13)/13)| / (2*sqrt(13)) <= C  (1 -> 0.8731300)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a ∈ Finset.Icc 1 12, |((Finset.Icc 1 12).sum (fun x => Real.cos (2 * Real.pi * (((a * x + x ^ 11) % 13 : ℕ) : ℝ) / 13)))| / (2 * Real.sqrt 13) ≤ C

private noncomputable def angle (r : ℕ) : ℝ := 2*Real.pi*(r : ℝ)/13

private noncomputable def smallRat (r : ℕ) : ℝ :=
  (2*3.14159265358979323846 : ℝ)*((r : ℝ)/13)/512

set_option maxHeartbeats 400000 in
private theorem startBound (r : ℕ) (hr : r≤6) (c : ℝ)
    (hrnd : |(1-(smallRat r)^2/2)-c| ≤ 1/1000000000000) :
    |Real.cos (angle r/512)-c| ≤ 7/100000000000 := by
  have hrR : (r : ℝ) ≤ 6 := by exact_mod_cast hr
  have h0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hx : |smallRat r| ≤ 1/170 := by
    unfold smallRat
    rw [abs_of_nonneg (by positivity)]
    linarith only [hrR]
  have hxπ : |angle r/512-smallRat r| ≤ 1/1000000000000000 := by
    unfold angle smallRat
    apply abs_le.2
    have hlo := mul_nonneg (sub_nonneg.mpr Real.pi_gt_d20.le) h0
    have hhi := mul_nonneg (sub_nonneg.mpr Real.pi_lt_d20.le) h0
    constructor <;> nlinarith only [hlo,hhi,hrR]
  have hL := Real.abs_cos_sub_cos_le (angle r/512) (smallRat r)
  have hT := Real.cos_bound (hx.trans (by norm_num))
  have hP := pow_le_pow_left₀ (abs_nonneg (smallRat r)) hx 4
  have hB := abs_sub_le (Real.cos (angle r/512)) (Real.cos (smallRat r)) c
  have hB' := abs_sub_le (Real.cos (smallRat r)) (1-(smallRat r)^2/2) c
  linarith only [hB,hB',hL,hT,hP,hrnd,hxπ]

private theorem dblAt (x : ℝ) (k : ℕ) (c d : ℝ) {e : ℝ}
    (h : |Real.cos ((2 : ℝ)^k*x)-c| ≤ e) (hc : |c| ≤ 1)
    (hd : |(2*c^2-1)-d| ≤ 1/1000000000000) :
    |Real.cos ((2 : ℝ)^(k+1)*x)-d| ≤ 4*e+1/1000000000000 := by
  let t := (2 : ℝ)^k*x
  have hr : (2 : ℝ)^(k+1)*x = 2*t := by unfold t; rw [pow_succ]; ring
  have hSum : |Real.cos t+c| ≤ 2 := by
    have hv : |Real.cos t| ≤ 1 := abs_le.2 ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    exact (abs_add_le _ _).trans (by linarith only [hc,hv])
  have hf : |Real.cos (2*t)-(2*c^2-1)| = 2* |Real.cos t-c| * |Real.cos t+c| := by
    rw [Real.cos_two_mul]
    have hEq : 2*Real.cos t^2-1-(2*c^2-1) = 2*(Real.cos t-c)*(Real.cos t+c) := by ring
    rw [hEq,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hSmall : |Real.cos (2*t)-(2*c^2-1)| ≤ 4*e := by
    rw [hf]
    have hProd := mul_le_mul h hSum (abs_nonneg _) ((abs_nonneg _).trans h)
    linarith only [hProd]
  rw [hr]
  exact (abs_sub_le (Real.cos (2*t)) (2*c^2-1) d).trans (add_le_add hSmall hd)

private theorem certified0 : |Real.cos (angle 0) - (1000000000000/1000000000000 : ℝ)| ≤ 1/50000 := by
  have h₀ := startBound 0 (by decide) (1000000000000/1000000000000 : ℝ) (by norm_num [smallRat])
  have h0 : |Real.cos ((2 : ℝ)^0*(angle 0/512)) - (1000000000000/1000000000000 : ℝ)| ≤ 7/100000000000 := by
    simpa only [pow_zero,one_mul] using h₀
  have h1 := dblAt (angle 0 / 512) 0 (1000000000000/1000000000000 : ℝ) (1000000000000/1000000000000 : ℝ) h0
    (by norm_num) (by norm_num)
  have h2 := dblAt (angle 0 / 512) 1 (1000000000000/1000000000000 : ℝ) (1000000000000/1000000000000 : ℝ) h1
    (by norm_num) (by norm_num)
  have h3 := dblAt (angle 0 / 512) 2 (1000000000000/1000000000000 : ℝ) (1000000000000/1000000000000 : ℝ) h2
    (by norm_num) (by norm_num)
  have h4 := dblAt (angle 0 / 512) 3 (1000000000000/1000000000000 : ℝ) (1000000000000/1000000000000 : ℝ) h3
    (by norm_num) (by norm_num)
  have h5 := dblAt (angle 0 / 512) 4 (1000000000000/1000000000000 : ℝ) (1000000000000/1000000000000 : ℝ) h4
    (by norm_num) (by norm_num)
  have h6 := dblAt (angle 0 / 512) 5 (1000000000000/1000000000000 : ℝ) (1000000000000/1000000000000 : ℝ) h5
    (by norm_num) (by norm_num)
  have h7 := dblAt (angle 0 / 512) 6 (1000000000000/1000000000000 : ℝ) (1000000000000/1000000000000 : ℝ) h6
    (by norm_num) (by norm_num)
  have h8 := dblAt (angle 0 / 512) 7 (1000000000000/1000000000000 : ℝ) (1000000000000/1000000000000 : ℝ) h7
    (by norm_num) (by norm_num)
  have h9 := dblAt (angle 0 / 512) 8 (1000000000000/1000000000000 : ℝ) (1000000000000/1000000000000 : ℝ) h8
    (by norm_num) (by norm_num)
  have hx : (2 : ℝ)^9*(angle 0/512) = angle 0 := by norm_num; ring
  rw [hx] at h9
  exact h9.trans (by norm_num)

private theorem certified1 : |Real.cos (angle 1) - (885455947496/1000000000000 : ℝ)| ≤ 1/50000 := by
  have h₀ := startBound 1 (by decide) (999999554443/1000000000000 : ℝ) (by norm_num [smallRat])
  have h0 : |Real.cos ((2 : ℝ)^0*(angle 1/512)) - (999999554443/1000000000000 : ℝ)| ≤ 7/100000000000 := by
    simpa only [pow_zero,one_mul] using h₀
  have h1 := dblAt (angle 1 / 512) 0 (999999554443/1000000000000 : ℝ) (999998217772/1000000000000 : ℝ) h0
    (by norm_num) (by norm_num)
  have h2 := dblAt (angle 1 / 512) 1 (999998217772/1000000000000 : ℝ) (999992871094/1000000000000 : ℝ) h1
    (by norm_num) (by norm_num)
  have h3 := dblAt (angle 1 / 512) 2 (999992871094/1000000000000 : ℝ) (999971484478/1000000000000 : ℝ) h2
    (by norm_num) (by norm_num)
  have h4 := dblAt (angle 1 / 512) 3 (999971484478/1000000000000 : ℝ) (999885939538/1000000000000 : ℝ) h3
    (by norm_num) (by norm_num)
  have h5 := dblAt (angle 1 / 512) 4 (999885939538/1000000000000 : ℝ) (999543784172/1000000000000 : ℝ) h4
    (by norm_num) (by norm_num)
  have h6 := dblAt (angle 1 / 512) 5 (999543784172/1000000000000 : ℝ) (998175552954/1000000000000 : ℝ) h5
    (by norm_num) (by norm_num)
  have h7 := dblAt (angle 1 / 512) 6 (998175552954/1000000000000 : ℝ) (992708869030/1000000000000 : ℝ) h6
    (by norm_num) (by norm_num)
  have h8 := dblAt (angle 1 / 512) 7 (992708869030/1000000000000 : ℝ) (970941797302/1000000000000 : ℝ) h7
    (by norm_num) (by norm_num)
  have h9 := dblAt (angle 1 / 512) 8 (970941797302/1000000000000 : ℝ) (885455947496/1000000000000 : ℝ) h8
    (by norm_num) (by norm_num)
  have hx : (2 : ℝ)^9*(angle 1/512) = angle 1 := by norm_num; ring
  rw [hx] at h9
  exact h9.trans (by norm_num)

private theorem certified2 : |Real.cos (angle 2) - (568064693043/1000000000000 : ℝ)| ≤ 1/50000 := by
  have h₀ := startBound 2 (by decide) (999998217773/1000000000000 : ℝ) (by norm_num [smallRat])
  have h0 : |Real.cos ((2 : ℝ)^0*(angle 2/512)) - (999998217773/1000000000000 : ℝ)| ≤ 7/100000000000 := by
    simpa only [pow_zero,one_mul] using h₀
  have h1 := dblAt (angle 2 / 512) 0 (999998217773/1000000000000 : ℝ) (999992871098/1000000000000 : ℝ) h0
    (by norm_num) (by norm_num)
  have h2 := dblAt (angle 2 / 512) 1 (999992871098/1000000000000 : ℝ) (999971484494/1000000000000 : ℝ) h1
    (by norm_num) (by norm_num)
  have h3 := dblAt (angle 2 / 512) 2 (999971484494/1000000000000 : ℝ) (999885939602/1000000000000 : ℝ) h2
    (by norm_num) (by norm_num)
  have h4 := dblAt (angle 2 / 512) 3 (999885939602/1000000000000 : ℝ) (999543784428/1000000000000 : ℝ) h3
    (by norm_num) (by norm_num)
  have h5 := dblAt (angle 2 / 512) 4 (999543784428/1000000000000 : ℝ) (998175553977/1000000000000 : ℝ) h4
    (by norm_num) (by norm_num)
  have h6 := dblAt (angle 2 / 512) 5 (998175553977/1000000000000 : ℝ) (992708873115/1000000000000 : ℝ) h5
    (by norm_num) (by norm_num)
  have h7 := dblAt (angle 2 / 512) 6 (992708873115/1000000000000 : ℝ) (970941813523/1000000000000 : ℝ) h6
    (by norm_num) (by norm_num)
  have h8 := dblAt (angle 2 / 512) 7 (970941813523/1000000000000 : ℝ) (885456010495/1000000000000 : ℝ) h7
    (by norm_num) (by norm_num)
  have h9 := dblAt (angle 2 / 512) 8 (885456010495/1000000000000 : ℝ) (568064693043/1000000000000 : ℝ) h8
    (by norm_num) (by norm_num)
  have hx : (2 : ℝ)^9*(angle 2/512) = angle 2 := by norm_num; ring
  rw [hx] at h9
  exact h9.trans (by norm_num)

private theorem certified3 : |Real.cos (angle 3) - (120536117186/1000000000000 : ℝ)| ≤ 1/50000 := by
  have h₀ := startBound 3 (by decide) (999995989988/1000000000000 : ℝ) (by norm_num [smallRat])
  have h0 : |Real.cos ((2 : ℝ)^0*(angle 3/512)) - (999995989988/1000000000000 : ℝ)| ≤ 7/100000000000 := by
    simpa only [pow_zero,one_mul] using h₀
  have h1 := dblAt (angle 3 / 512) 0 (999995989988/1000000000000 : ℝ) (999983959984/1000000000000 : ℝ) h0
    (by norm_num) (by norm_num)
  have h2 := dblAt (angle 3 / 512) 1 (999983959984/1000000000000 : ℝ) (999935840451/1000000000000 : ℝ) h1
    (by norm_num) (by norm_num)
  have h3 := dblAt (angle 3 / 512) 2 (999935840451/1000000000000 : ℝ) (999743370037/1000000000000 : ℝ) h2
    (by norm_num) (by norm_num)
  have h4 := dblAt (angle 3 / 512) 3 (999743370037/1000000000000 : ℝ) (998973611866/1000000000000 : ℝ) h3
    (by norm_num) (by norm_num)
  have h5 := dblAt (angle 3 / 512) 4 (998973611866/1000000000000 : ℝ) (995896554409/1000000000000 : ℝ) h4
    (by norm_num) (by norm_num)
  have h6 := dblAt (angle 3 / 512) 5 (995896554409/1000000000000 : ℝ) (983619894167/1000000000000 : ℝ) h5
    (by norm_num) (by norm_num)
  have h7 := dblAt (angle 3 / 512) 6 (983619894167/1000000000000 : ℝ) (935016192402/1000000000000 : ℝ) h6
    (by norm_num) (by norm_num)
  have h8 := dblAt (angle 3 / 512) 7 (935016192402/1000000000000 : ℝ) (748510560108/1000000000000 : ℝ) h7
    (by norm_num) (by norm_num)
  have h9 := dblAt (angle 3 / 512) 8 (748510560108/1000000000000 : ℝ) (120536117186/1000000000000 : ℝ) h8
    (by norm_num) (by norm_num)
  have hx : (2 : ℝ)^9*(angle 3/512) = angle 3 := by norm_num; ring
  rw [hx] at h9
  exact h9.trans (by norm_num)

private theorem certified4 : |Real.cos (angle 4) - (-354605896594/1000000000000 : ℝ)| ≤ 1/50000 := by
  have h₀ := startBound 4 (by decide) (999992871091/1000000000000 : ℝ) (by norm_num [smallRat])
  have h0 : |Real.cos ((2 : ℝ)^0*(angle 4/512)) - (999992871091/1000000000000 : ℝ)| ≤ 7/100000000000 := by
    simpa only [pow_zero,one_mul] using h₀
  have h1 := dblAt (angle 4 / 512) 0 (999992871091/1000000000000 : ℝ) (999971484466/1000000000000 : ℝ) h0
    (by norm_num) (by norm_num)
  have h2 := dblAt (angle 4 / 512) 1 (999971484466/1000000000000 : ℝ) (999885939490/1000000000000 : ℝ) h1
    (by norm_num) (by norm_num)
  have h3 := dblAt (angle 4 / 512) 2 (999885939490/1000000000000 : ℝ) (999543783980/1000000000000 : ℝ) h2
    (by norm_num) (by norm_num)
  have h4 := dblAt (angle 4 / 512) 3 (999543783980/1000000000000 : ℝ) (998175552186/1000000000000 : ℝ) h3
    (by norm_num) (by norm_num)
  have h5 := dblAt (angle 4 / 512) 4 (998175552186/1000000000000 : ℝ) (992708865964/1000000000000 : ℝ) h4
    (by norm_num) (by norm_num)
  have h6 := dblAt (angle 4 / 512) 5 (992708865964/1000000000000 : ℝ) (970941785127/1000000000000 : ℝ) h5
    (by norm_num) (by norm_num)
  have h7 := dblAt (angle 4 / 512) 6 (970941785127/1000000000000 : ℝ) (885455900211/1000000000000 : ℝ) h6
    (by norm_num) (by norm_num)
  have h8 := dblAt (angle 4 / 512) 7 (885455900211/1000000000000 : ℝ) (568064302437/1000000000000 : ℝ) h7
    (by norm_num) (by norm_num)
  have h9 := dblAt (angle 4 / 512) 8 (568064302437/1000000000000 : ℝ) (-354605896594/1000000000000 : ℝ) h8
    (by norm_num) (by norm_num)
  have hx : (2 : ℝ)^9*(angle 4/512) = angle 4 := by norm_num; ring
  rw [hx] at h9
  exact h9.trans (by norm_num)

private theorem certified5 : |Real.cos (angle 5) - (-748512241564/1000000000000 : ℝ)| ≤ 1/50000 := by
  have h₀ := startBound 5 (by decide) (999988861079/1000000000000 : ℝ) (by norm_num [smallRat])
  have h0 : |Real.cos ((2 : ℝ)^0*(angle 5/512)) - (999988861079/1000000000000 : ℝ)| ≤ 7/100000000000 := by
    simpa only [pow_zero,one_mul] using h₀
  have h1 := dblAt (angle 5 / 512) 0 (999988861079/1000000000000 : ℝ) (999955444564/1000000000000 : ℝ) h0
    (by norm_num) (by norm_num)
  have h2 := dblAt (angle 5 / 512) 1 (999955444564/1000000000000 : ℝ) (999821782226/1000000000000 : ℝ) h1
    (by norm_num) (by norm_num)
  have h3 := dblAt (angle 5 / 512) 2 (999821782226/1000000000000 : ℝ) (999287192427/1000000000000 : ℝ) h2
    (by norm_num) (by norm_num)
  have h4 := dblAt (angle 5 / 512) 3 (999287192427/1000000000000 : ℝ) (997149785897/1000000000000 : ℝ) h3
    (by norm_num) (by norm_num)
  have h5 := dblAt (angle 5 / 512) 4 (997149785897/1000000000000 : ℝ) (988615391029/1000000000000 : ℝ) h4
    (by norm_num) (by norm_num)
  have h6 := dblAt (angle 5 / 512) 5 (988615391029/1000000000000 : ℝ) (954720782759/1000000000000 : ℝ) h5
    (by norm_num) (by norm_num)
  have h7 := dblAt (angle 5 / 512) 6 (954720782759/1000000000000 : ℝ) (822983546064/1000000000000 : ℝ) h6
    (by norm_num) (by norm_num)
  have h8 := dblAt (angle 5 / 512) 7 (822983546064/1000000000000 : ℝ) (354603834184/1000000000000 : ℝ) h7
    (by norm_num) (by norm_num)
  have h9 := dblAt (angle 5 / 512) 8 (354603834184/1000000000000 : ℝ) (-748512241564/1000000000000 : ℝ) h8
    (by norm_num) (by norm_num)
  have hx : (2 : ℝ)^9*(angle 5/512) = angle 5 := by norm_num; ring
  rw [hx] at h9
  exact h9.trans (by norm_num)

private theorem certified6 : |Real.cos (angle 6) - (-970942738107/1000000000000 : ℝ)| ≤ 1/50000 := by
  have h₀ := startBound 6 (by decide) (999983959954/1000000000000 : ℝ) (by norm_num [smallRat])
  have h0 : |Real.cos ((2 : ℝ)^0*(angle 6/512)) - (999983959954/1000000000000 : ℝ)| ≤ 7/100000000000 := by
    simpa only [pow_zero,one_mul] using h₀
  have h1 := dblAt (angle 6 / 512) 0 (999983959954/1000000000000 : ℝ) (999935840331/1000000000000 : ℝ) h0
    (by norm_num) (by norm_num)
  have h2 := dblAt (angle 6 / 512) 1 (999935840331/1000000000000 : ℝ) (999743369557/1000000000000 : ℝ) h1
    (by norm_num) (by norm_num)
  have h3 := dblAt (angle 6 / 512) 2 (999743369557/1000000000000 : ℝ) (998973609946/1000000000000 : ℝ) h2
    (by norm_num) (by norm_num)
  have h4 := dblAt (angle 6 / 512) 3 (998973609946/1000000000000 : ℝ) (995896546737/1000000000000 : ℝ) h3
    (by norm_num) (by norm_num)
  have h5 := dblAt (angle 6 / 512) 4 (995896546737/1000000000000 : ℝ) (983619863605/1000000000000 : ℝ) h4
    (by norm_num) (by norm_num)
  have h6 := dblAt (angle 6 / 512) 5 (983619863605/1000000000000 : ℝ) (935016072157/1000000000000 : ℝ) h5
    (by norm_num) (by norm_num)
  have h7 := dblAt (angle 6 / 512) 6 (935016072157/1000000000000 : ℝ) (748510110384/1000000000000 : ℝ) h6
    (by norm_num) (by norm_num)
  have h8 := dblAt (angle 6 / 512) 7 (748510110384/1000000000000 : ℝ) (120534770694/1000000000000 : ℝ) h7
    (by norm_num) (by norm_num)
  have h9 := dblAt (angle 6 / 512) 8 (120534770694/1000000000000 : ℝ) (-970942738107/1000000000000 : ℝ) h8
    (by norm_num) (by norm_num)
  have hx : (2 : ℝ)^9*(angle 6/512) = angle 6 := by norm_num; ring
  rw [hx] at h9
  exact h9.trans (by norm_num)

private noncomputable def approximation : ℕ → ℝ
  | 0 => (1000000000000/1000000000000 : ℝ)
  | 1 => (885455947496/1000000000000 : ℝ)
  | 2 => (568064693043/1000000000000 : ℝ)
  | 3 => (120536117186/1000000000000 : ℝ)
  | 4 => (-354605896594/1000000000000 : ℝ)
  | 5 => (-748512241564/1000000000000 : ℝ)
  | 6 => (-970942738107/1000000000000 : ℝ)
  | 7 => (-970942738107/1000000000000 : ℝ)
  | 8 => (-748512241564/1000000000000 : ℝ)
  | 9 => (-354605896594/1000000000000 : ℝ)
  | 10 => (120536117186/1000000000000 : ℝ)
  | 11 => (568064693043/1000000000000 : ℝ)
  | 12 => (885455947496/1000000000000 : ℝ)
  | _ => 0

private theorem residue_bound (r : ℕ) (hr : r<13) :
    |Real.cos (angle r)-approximation r| ≤ 1/50000 := by
  interval_cases r
  · exact certified0
  · exact certified1
  · exact certified2
  · exact certified3
  · exact certified4
  · exact certified5
  · exact certified6
  · have hangle : angle 7 = 2*Real.pi-angle 6 := by
      unfold angle
      norm_num
      ring
    rw [hangle,Real.cos_two_pi_sub]
    exact certified6
  · have hangle : angle 8 = 2*Real.pi-angle 5 := by
      unfold angle
      norm_num
      ring
    rw [hangle,Real.cos_two_pi_sub]
    exact certified5
  · have hangle : angle 9 = 2*Real.pi-angle 4 := by
      unfold angle
      norm_num
      ring
    rw [hangle,Real.cos_two_pi_sub]
    exact certified4
  · have hangle : angle 10 = 2*Real.pi-angle 3 := by
      unfold angle
      norm_num
      ring
    rw [hangle,Real.cos_two_pi_sub]
    exact certified3
  · have hangle : angle 11 = 2*Real.pi-angle 2 := by
      unfold angle
      norm_num
      ring
    rw [hangle,Real.cos_two_pi_sub]
    exact certified2
  · have hangle : angle 12 = 2*Real.pi-angle 1 := by
      unfold angle
      norm_num
      ring
    rw [hangle,Real.cos_two_pi_sub]
    exact certified1

private theorem interval12 : Finset.Icc (1 : ℕ) 12 = {1,2,3,4,5,6,7,8,9,10,11,12} := by
  ext x
  simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
  omega

private noncomputable def approxSum (a : ℕ) : ℝ :=
  ∑ x ∈ Finset.Icc 1 12, approximation ((a*x+x^11)%13)

private theorem approxBound (a : ℕ) (h : a ∈ Finset.Icc 1 12) :
    |approxSum a| ≤ 62963/10000 := by
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.1 h
  interval_cases a <;>
    norm_num [approxSum,interval12,Finset.sum_insert,Finset.sum_singleton,approximation]

private noncomputable def cosSum (a : ℕ) : ℝ :=
  ∑ x ∈ Finset.Icc 1 12, Real.cos (angle ((a*x+x^11)%13))

private theorem sumError (a : ℕ) : |cosSum a-approxSum a| ≤ 12*(1/50000 : ℝ) := by
  unfold cosSum approxSum
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ Finset.Icc 1 12,
        |Real.cos (angle ((a*x+x^11)%13))-approximation ((a*x+x^11)%13)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.Icc 1 12,(1/50000 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      exact residue_bound _ (Nat.mod_lt _ (by decide))
    _ = _ := by rw [Finset.sum_const,Nat.card_Icc]; norm_num

private theorem absSum_bound (a : ℕ) (ha : a ∈ Finset.Icc 1 12) :
    |cosSum a| ≤ 629654/100000 := by
  have hTri : |cosSum a| ≤ |cosSum a-approxSum a| + |approxSum a| := by
    simpa only [sub_zero] using abs_sub_le (cosSum a) (approxSum a) (0 : ℝ)
  have hAdd := add_le_add (sumError a) (approxBound a ha)
  have hEnd : 12*(1/50000 : ℝ)+62963/10000 = 629654/100000 := by norm_num
  exact (hTri.trans hAdd).trans_eq hEnd

private theorem sqrtRatio :
    (629654/100000 : ℝ) ≤ (8732/10000)*(2*Real.sqrt 13) := by
  have hsqrt : (360555/100000 : ℝ) ≤ Real.sqrt 13 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  calc
    _ ≤ (8732/10000 : ℝ)*(2*(360555/100000)) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) (by norm_num)

private theorem ratio_bound (a : ℕ) (ha : a ∈ Finset.Icc 1 12) :
    |cosSum a| / (2*Real.sqrt 13) ≤ (8732/10000 : ℝ) := by
  have hPos : 0 < (2 : ℝ)*Real.sqrt 13 := mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))
  exact (div_le_iff₀ hPos).2 ((absSum_bound a ha).trans sqrtRatio)

set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (8732/10000) := by
  unfold target_pred
  simpa only [cosSum,angle] using ratio_bound

#print axioms target_bound

end SharpBounds
