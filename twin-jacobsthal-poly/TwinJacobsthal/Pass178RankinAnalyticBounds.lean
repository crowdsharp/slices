import TwinJacobsthal.Pass178RankinLogInterval

namespace TwinJacobsthal.Pass178
open Pass170
open scoped BigOperators
noncomputable section

/-- The negative branch clips the argument before taking a reciprocal. -/
def expHiSigned16 (r : ℚ) : ℚ :=
  if 0 ≤ r then expHi16 r else 1/expLo16 (min 15 (-r))

private theorem expLo16_pos {r : ℚ} (hr : 0 ≤ r) : 0 < expLo16 r := by
  unfold expLo16
  apply pow_pos
  unfold expTaylor
  have h := Finset.single_le_sum (f:=fun k : ℕ => (r/16)^k/(k.factorial:ℚ))
    (fun k _ => by positivity) (Finset.mem_range.mpr (by decide : 0 < 12))
  norm_num at h
  linarith only [h]

theorem exp_le_signed16 {r : ℚ} (hr : r ≤ 16) : Real.exp r ≤ (expHiSigned16 r:ℝ) := by
  by_cases h : 0 ≤ r
  · simpa only [expHiSigned16,if_pos h] using (exp_enclosure16 h hr).2
  · let t := min (15:ℚ) (-r)
    have ht : 0 ≤ t := le_min (by norm_num) (neg_nonneg.mpr (le_of_not_ge h))
    have hcap : t ≤ 16 := (min_le_left _ _).trans (by norm_num)
    have hclip : r ≤ -t := by linarith only [min_le_right (15:ℚ) (-r)]
    have htR : (0:ℝ) < (expLo16 t:ℝ) := by exact_mod_cast expLo16_pos ht
    have hR : (r:ℝ) ≤ -(t:ℝ) := by exact_mod_cast hclip
    have he := Real.exp_le_exp.mpr hR
    rw [Real.exp_neg,← one_div] at he
    unfold expHiSigned16
    rw [if_neg h, Rat.cast_div,Rat.cast_one]
    exact he.trans (one_div_le_one_div_of_le htR (exp_enclosure16 ht hcap).1)

private noncomputable def roundExpArg (r : ℚ) : ℚ := (Int.ceil (10^9*r):ℚ)/10^9

private theorem le_roundExpArg (r : ℚ) : r ≤ roundExpArg r := by
  unfold roundExpArg
  apply (le_div_iff₀ (by norm_num)).mpr
  simpa only [mul_comm] using Int.le_ceil ((10^9:ℚ)*r)

def expHiRounded16 (r : ℚ) : ℚ := expHiSigned16 (roundExpArg r)

theorem exp_le_rounded16 {r : ℚ} (hr : r ≤ 16) : Real.exp r ≤ (expHiRounded16 r:ℝ) := by
  have h₁ := le_roundExpArg r
  have h₂ : roundExpArg r ≤ 16 := by
    have h : Int.ceil (10^9*r) ≤ (16000000000:ℤ) := Int.ceil_le.mpr (by push_cast; linarith only [hr])
    unfold roundExpArg
    apply (div_le_iff₀ (by norm_num)).mpr
    have hQ : ((Int.ceil (10^9*r):ℤ):ℚ) ≤ 16000000000 := by exact_mod_cast h
    norm_num
    exact hQ
  exact (Real.exp_le_exp.mpr (by exact_mod_cast h₁)).trans (exp_le_signed16 h₂)

def rankinXiLog (b : RankinBox) : ℚ := q6 (RankinBox.L1lo b)/3-1/10^6

def rankinWheelUpper (b : RankinBox) : ℚ :=
  (124/10^6:ℚ)*(q6 (RankinBox.L1hi b))^3*(q6 (RankinBox.L3hi b))^2/(q6 (RankinBox.L2lo b))^4+1/10^6

def rankinMainArg (b : RankinBox) : ℚ :=
  -(3/4:ℚ)*q6 (RankinBox.L3lo b)*q6 (RankinBox.L1lo b)/q6 (RankinBox.lnYhi b)+q6 (RankinBox.expEtaHi b)-1+3192/10000+8653/10000

/-- Account for the propagated rounding of the box inputs. -/
def outwardRankinBox (b : RankinBox) : RankinBox :=
  { b with lnWhi := (RankinBox.lnWhi b)+1, expXiErr := (RankinBox.expXiErr b)+1 }

def checkRankinAnalyticNumbers (b : RankinBox) : Bool :=
  checkRankinBoxAlgebra (outwardRankinBox b) &&
    decide (q6 (RankinBox.L2lo b) ≤ 16 ∧ q6 (RankinBox.L2hi b) ≤ 16 ∧ q6 (RankinBox.L3lo b) ≤ 16 ∧ q6 (RankinBox.L3hi b) ≤ 16 ∧
      q6 (Pass170.RankinBox.lnWhi (outwardRankinBox b)) ≤ 16 ∧ rankinMainArg b ≤ 16 ∧ -rankinXiLog b/4 ≤ 16 ∧
      -q6 (RankinBox.L1lo b)+12 ≤ 16 ∧ -q6 (RankinBox.L1lo b)/3+12 ≤ 16) &&
    decide (expHi16 (q6 (RankinBox.L2lo b)) ≤ q6 (RankinBox.L1lo b)) &&
    decide (q6 (RankinBox.L1hi b) ≤ expLo16 (q6 (RankinBox.L2hi b))) &&
    decide (expHi16 (q6 (RankinBox.L3lo b)) ≤ q6 (RankinBox.L2lo b)) &&
    decide (q6 (RankinBox.L2hi b) ≤ expLo16 (q6 (RankinBox.L3hi b))) &&
    decide (expHi16 ((3/4:ℚ)*q6 (RankinBox.L3hi b)) ≤ q6 (RankinBox.expEtaHi b)) &&
    decide (roundExpArg (rankinWheelUpper b) ≤ expLo16 (q6 (Pass170.RankinBox.lnWhi (outwardRankinBox b)))) &&
    decide (expHiRounded16 (rankinMainArg b) ≤ q6 (RankinBox.expMainHi b)) &&
    decide (expHiSigned16 (-rankinXiLog b/4) ≤ q6 (Pass170.RankinBox.expXiErr (outwardRankinBox b))) &&
    decide (expHiSigned16 (-q6 (RankinBox.L1lo b)+12) ≤ q6 (RankinBox.expEnd b)) &&
    decide (expHiSigned16 (-q6 (RankinBox.L1lo b)/3+12) ≤ q6 (RankinBox.expSq b))

structure RankinRealBounds (b : RankinBox) : Prop where
  algebra : checkRankinBoxAlgebra (outwardRankinBox b) = true
  logL1 : ∀ {x : ℝ}, (q6 (RankinBox.L1lo b):ℝ) ≤ x → x ≤ (q6 (RankinBox.L1hi b):ℝ) →
    (q6 (RankinBox.L2lo b):ℝ) ≤ Real.log x ∧ Real.log x ≤ (q6 (RankinBox.L2hi b):ℝ)
  logL2 : ∀ {x : ℝ}, (q6 (RankinBox.L2lo b):ℝ) ≤ x → x ≤ (q6 (RankinBox.L2hi b):ℝ) →
    (q6 (RankinBox.L3lo b):ℝ) ≤ Real.log x ∧ Real.log x ≤ (q6 (RankinBox.L3hi b):ℝ)
  eta : Real.exp (((3/4:ℚ)*q6 (RankinBox.L3hi b) : ℚ):ℝ) ≤ (q6 (RankinBox.expEtaHi b):ℝ)
  wheel : (rankinWheelUpper b:ℝ) ≤ Real.exp (q6 (Pass170.RankinBox.lnWhi (outwardRankinBox b)))
  smooth : Real.exp (rankinMainArg b) ≤ (q6 (RankinBox.expMainHi b):ℝ)
  xi : Real.exp ((-rankinXiLog b/4:ℚ):ℝ) ≤ (q6 (Pass170.RankinBox.expXiErr (outwardRankinBox b)):ℝ)
  endpoint : Real.exp ((-q6 (RankinBox.L1lo b)+12:ℚ):ℝ) ≤ (q6 (RankinBox.expEnd b):ℝ)
  square : Real.exp ((-q6 (RankinBox.L1lo b)/3+12:ℚ):ℝ) ≤ (q6 (RankinBox.expSq b):ℝ)

private theorem logs_of_bracket {a b lo hi : ℚ} {x : ℝ}
    (h₀ : 0 ≤ lo) (h₁ : lo ≤ 16) (h₂ : 0 ≤ hi) (h₃ : hi ≤ 16)
    (hlo : expHi16 lo ≤ a) (hhi : b ≤ expLo16 hi) (ha : (a:ℝ) ≤ x) (hb : x ≤ (b:ℝ)) :
    (lo:ℝ) ≤ Real.log x ∧ Real.log x ≤ (hi:ℝ) := by
  have hL : (expHi16 lo:ℝ) ≤ (a:ℝ) := by exact_mod_cast hlo
  have hU : (b:ℝ) ≤ (expLo16 hi:ℝ) := by exact_mod_cast hhi
  have he := (exp_enclosure16 h₀ h₁).2.trans (hL.trans ha)
  have hx := (Real.exp_pos _).trans_le he
  exact ⟨(Real.le_log_iff_exp_le hx).mpr he,
    (Real.log_le_iff_le_exp hx).mpr (hb.trans (hU.trans (exp_enclosure16 h₂ h₃).1))⟩

theorem rankin_real_bounds_of_check {b : RankinBox} (h : checkRankinAnalyticNumbers b = true) :
    RankinRealBounds b := by
  have hq (n : ℕ) : 0 ≤ q6 n := by unfold q6; positivity
  simp only [checkRankinAnalyticNumbers,Bool.and_assoc,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨ha,⟨h₂,h₂',h₃,h₃',hW,hm,hx,he,hs⟩,hA,hA',hB,hB',hC,hD,hE,hF,hG,hH⟩ := h
  refine ⟨ha,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact logs_of_bracket (hq _) h₂ (hq _) h₂' hA hA'
  · exact logs_of_bracket (hq _) h₃ (hq _) h₃' hB hB'
  · exact (exp_enclosure16 (mul_nonneg (by norm_num) (hq _))
      (by linarith only [h₃',hq (RankinBox.L3hi b)])).2.trans (by exact_mod_cast hC)
  · have hd := (le_roundExpArg (rankinWheelUpper b)).trans hD
    exact (by exact_mod_cast hd : (rankinWheelUpper b:ℝ) ≤ (expLo16 (q6 (Pass170.RankinBox.lnWhi (outwardRankinBox b))):ℝ)).trans
      (exp_enclosure16 (hq _) hW).1
  · exact (exp_le_rounded16 hm).trans (by exact_mod_cast hE)
  · exact (exp_le_signed16 hx).trans (by exact_mod_cast hF)
  · exact (exp_le_signed16 he).trans (by exact_mod_cast hG)
  · exact (exp_le_signed16 hs).trans (by exact_mod_cast hH)

end
end TwinJacobsthal.Pass178
