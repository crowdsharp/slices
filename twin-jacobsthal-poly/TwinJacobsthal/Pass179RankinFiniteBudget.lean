import TwinJacobsthal.Pass179RankinLength

namespace TwinJacobsthal.Pass179
open Pass170 Pass178
noncomputable section

def rankinLengthFactorLo (b : RankinBox) : ℚ :=
  (124/10^6:ℚ)*(q6 (RankinBox.L1lo b))^3*(q6 (RankinBox.L3lo b))^2/(q6 (RankinBox.L2hi b))^4

def rankinLengthFactorHi (b : RankinBox) : ℚ := rankinWheelUpper b-1/10^6

def rankinFiniteBudget (b : RankinBox) : ℚ :=
  let sumH : ℚ := 12845/10000
  let sumH2 : ℚ := 17877/10000
  let W := rankinWheelUpper b
  let X := rankinXiLog b
  let logW := q6 (Pass170.RankinBox.lnWhi (outwardRankinBox b))
  let G := (63115837/10^9:ℚ)*X^2+(51637834/10^8:ℚ)*X+52948607/10^8-
    (183771/10000:ℚ)*q6 (Pass170.RankinBox.expXiErr (outwardRankinBox b))
  let smooth := 2*(20001/10000:ℚ)*q6 (RankinBox.lnYhi b)*q6 (RankinBox.expMainHi b)
  let cofactor := sumH^2*((logW/2+1)^2+(logW+1)^2/4)/G
  let endpoint := (sumH*W)^2/G*q6 (RankinBox.expEnd b)
  let square := 25*(sumH2*W)^2/X^2*q6 (RankinBox.expSq b)
  rankinLengthFactorHi b*(smooth+cofactor+endpoint+square)*
    ((2518824/10^6:ℚ)/6)/(q6 (RankinBox.lnYlo b))^2*(q7 (RankinBox.lnb1e7 b)+q6 (RankinBox.ln2b b))

def checkRankinFiniteBudget (b : RankinBox) : Bool :=
  decide ((1/6:ℚ) ≤ rankinLengthFactorLo b) && decide (rankinFiniteBudget b ≤ 73/1000)

theorem rankin_finite_budget_of_check {b : RankinBox} (h : checkRankinFiniteBudget b = true) :
    (1/6:ℚ) ≤ rankinLengthFactorLo b ∧ rankinFiniteBudget b ≤ 73/1000 := by
  simpa only [checkRankinFiniteBudget,Bool.and_eq_true,decide_eq_true_eq] using h

private theorem rankin_algebra_inputs {b : RankinBox} (h : checkRankinBoxAlgebra b = true) :
    (294444/100000:ℚ) ≤ q6 (RankinBox.lnYlo b) ∧ (3/4:ℚ)*q6 (RankinBox.L3hi b)/q6 (RankinBox.lnYlo b) ≤ 1/3 ∧
      q6 (RankinBox.lnYlo b) ≤ q6 (RankinBox.L1lo b)*q6 (RankinBox.L3lo b)/(4*q6 (RankinBox.L2hi b)) ∧
      q6 (RankinBox.L1hi b)*q6 (RankinBox.L3hi b)/(4*q6 (RankinBox.L2lo b)) ≤ q6 (RankinBox.lnYhi b) := by
  have h' := of_decide_eq_true h
  exact ⟨h'.2.1,h'.2.2.1,h'.2.2.2.2.1,h'.2.2.2.2.2.1⟩

def rankinLogY (x : ℕ) : ℝ :=
  let L := Real.log (x:ℝ)
  L*Real.log (Real.log L)/(4*Real.log L)

def rankinEta (x : ℕ) : ℝ := (3/4:ℝ)*Real.log (Real.log (Real.log (x:ℝ)))

structure RankinSmoothInputs (b : RankinBox) (x : ℕ) : Prop where
  positive : 0 < x
  length_floor : (x:ℝ)/6 ≤ rankinLengthReal x
  logY_bounds : (q6 (RankinBox.lnYlo b):ℝ) ≤ rankinLogY x ∧ rankinLogY x ≤ (q6 (RankinBox.lnYhi b):ℝ)
  logY_pos : 0 < rankinLogY x
  eta_pos : 0 ≤ rankinEta x
  eta_ratio : rankinEta x/rankinLogY x ≤ 1/3
  main_arg : -(rankinEta x)*Real.log (x:ℝ)/rankinLogY x+Real.exp (rankinEta x)-1+3192/10000+8653/10000 ≤
    (rankinMainArg b:ℝ)

theorem rankin_smooth_inputs_of_box {b : RankinBox} {lo hi n x : ℕ}
    (hp : checkPrimeLogBox b lo hi = true) (hidx : PrimeIndexBoxBounds b lo n x)
    (hreal : RankinRealBounds b) (hF : (1/6:ℚ) ≤ rankinLengthFactorLo b) : RankinSmoothInputs b x := by
  let L := Real.log (x:ℝ)
  let L₂ := Real.log L
  let L₃ := Real.log L₂
  have hq (k : ℕ) : 0 ≤ (q6 k:ℝ) := by unfold q6; positivity
  have ⟨hL₂a,hL₂b⟩ := hreal.logL1 hidx.log_lower hidx.log_upper
  have ⟨hL₃a,hL₃b⟩ := hreal.logL2 hL₂a hL₂b
  change (q6 (RankinBox.L2lo b):ℝ) ≤ L₂ at hL₂a
  change L₂ ≤ (q6 (RankinBox.L2hi b):ℝ) at hL₂b
  change (q6 (RankinBox.L3lo b):ℝ) ≤ L₃ at hL₃a
  change L₃ ≤ (q6 (RankinBox.L3hi b):ℝ) at hL₃b
  simp only [checkPrimeLogBox,Bool.and_assoc,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨_,_,_,_,_,_,_,hLlo,hL₂lo⟩,_,_,_,_,_⟩ := hp
  have hL₀ : 0 < (q6 (RankinBox.L1lo b):ℝ) := by exact_mod_cast hLlo
  have hL₂₀ : 0 < (q6 (RankinBox.L2lo b):ℝ) := by exact_mod_cast hL₂lo
  have hLpos : 0 < L := hL₀.trans_le hidx.log_lower
  have hL₂pos : 0 < L₂ := hL₂₀.trans_le hL₂a
  have hL₃pos : 0 ≤ L₃ := (hq _).trans hL₃a
  have hx : 0 < x := by
    by_contra h
    have hx0 : x = 0 := by omega
    simp [L,hx0] at hLpos
  have hLength : (x:ℝ)/6 ≤ rankinLengthReal x := by
    have hU : (rankinLengthFactorLo b:ℝ) * (x:ℝ) ≤ rankinLengthReal x := by
      have hx0 : 0 ≤ (x:ℝ) := Nat.cast_nonneg _
      have hn := mul_le_mul (pow_le_pow_left₀ hL₀.le hidx.log_lower 3)
        (pow_le_pow_left₀ (hq _) hL₃a 2) (sq_nonneg _) (pow_nonneg hLpos.le 3)
      have hm := mul_le_mul_of_nonneg_left hn (show 0≤(124/10^6:ℝ)*(x:ℝ) by positivity)
      have hf := div_le_div₀ (by positivity) hm (pow_pos hL₂pos 4) (pow_le_pow_left₀ hL₂pos.le hL₂b 4)
      unfold rankinLengthFactorLo rankinLengthReal
      push_cast
      convert hf using 1 <;> ring
    have hF' : (1/6:ℝ) ≤ (rankinLengthFactorLo b:ℝ) := by
      have h := (Rat.cast_le (K:=ℝ)).mpr hF
      push_cast at h
      exact h
    have hh := mul_le_mul_of_nonneg_right hF' (Nat.cast_nonneg (α:=ℝ) x)
    rw [show (1/6:ℝ)*(x:ℝ)=(x:ℝ)/6 by ring] at hh
    exact hh.trans hU
  obtain ⟨hypos,heta,hylo,hyhi⟩ := rankin_algebra_inputs hreal.algebra
  have hypos' : (294444/100000:ℝ) ≤ (q6 (RankinBox.lnYlo b):ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hypos
    push_cast at h
    exact h
  have hylo' : (q6 (RankinBox.lnYlo b):ℝ) ≤ (q6 (RankinBox.L1lo b):ℝ)*(q6 (RankinBox.L3lo b):ℝ)/(4*(q6 (RankinBox.L2hi b):ℝ)) := by exact_mod_cast hylo
  have hyhi' : (q6 (RankinBox.L1hi b):ℝ)*(q6 (RankinBox.L3hi b):ℝ)/(4*(q6 (RankinBox.L2lo b):ℝ)) ≤ (q6 (RankinBox.lnYhi b):ℝ) := by exact_mod_cast hyhi
  have hyL : (q6 (RankinBox.lnYlo b):ℝ) ≤ rankinLogY x := hylo'.trans
    (div_le_div₀ (by positivity)
      (mul_le_mul hidx.log_lower hL₃a (hq _) hLpos.le)
      (by positivity : 0 < 4*L₂) (by linarith only [hL₂b]))
  have hyU : rankinLogY x ≤ (q6 (RankinBox.lnYhi b):ℝ) := (div_le_div₀ (mul_nonneg (hq _) (hq _))
      (mul_le_mul hidx.log_upper hL₃b hL₃pos (hLpos.le.trans hidx.log_upper))
      (by positivity : 0 < 4*(q6 (RankinBox.L2lo b):ℝ)) (by linarith only [hL₂a])).trans hyhi'
  have hy₀ : 0 < rankinLogY x := (by linarith only [hypos'] : 0 < (q6 (RankinBox.lnYlo b):ℝ)).trans_le hyL
  have heta₀ : 0 ≤ rankinEta x := mul_nonneg (by norm_num) hL₃pos
  have heta' : rankinEta x/rankinLogY x ≤ 1/3 := by
    have h : ((3/4:ℝ)*(q6 (RankinBox.L3hi b):ℝ))/(q6 (RankinBox.lnYlo b):ℝ) ≤ 1/3 := by
      have h' := (Rat.cast_le (K:=ℝ)).mpr heta
      push_cast at h'
      exact h'
    exact (div_le_div₀ (mul_nonneg (by norm_num) (hq _))
      (mul_le_mul_of_nonneg_left hL₃b (by norm_num))
      (by linarith only [hypos'] : 0 < (q6 (RankinBox.lnYlo b):ℝ)) hyL).trans h
  refine ⟨hx,hLength,⟨hyL,hyU⟩,hy₀,heta₀,heta',?_⟩
  have hExp := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL₃b (by norm_num : (0:ℝ)≤3/4)))
  have he := hExp.trans (by simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using hreal.eta)
  have hn := mul_le_mul (mul_le_mul_of_nonneg_left hL₃a (by norm_num : (0:ℝ)≤3/4))
      hidx.log_lower hL₀.le heta₀
  have hnum : (3/4:ℝ)*(q6 (RankinBox.L3lo b):ℝ)*(q6 (RankinBox.L1lo b):ℝ) ≤ (3/4:ℝ)*L₃*L := hn
  have hmain := neg_le_neg (div_le_div₀ (mul_nonneg heta₀ hLpos.le) hnum hy₀ hyU)
  have hm' : -((3/4:ℝ)*L₃)*L/rankinLogY x ≤ -(3/4:ℝ)*(q6 (RankinBox.L3lo b):ℝ)*(q6 (RankinBox.L1lo b):ℝ)/(q6 (RankinBox.lnYhi b):ℝ) := by
    change -((3/4:ℝ)*L₃*L/rankinLogY x) ≤ -((3/4:ℝ)*(q6 (RankinBox.L3lo b):ℝ)*(q6 (RankinBox.L1lo b):ℝ)/(q6 (RankinBox.lnYhi b):ℝ)) at hmain
    convert hmain using 1 <;> ring
  unfold rankinMainArg
  push_cast
  change -((3/4:ℝ)*L₃)*L/rankinLogY x+Real.exp ((3/4:ℝ)*L₃)-1+3192/10000+8653/10000 ≤ _
  linarith only [he,hm']

end
end TwinJacobsthal.Pass179
