import TwinJacobsthal.Pass178RankinRealInterval

namespace TwinJacobsthal.Pass179
open Pass170 Pass178
noncomputable section

private noncomputable def logTwoLo : ℚ := 6931471805599/10^13
private noncomputable def logTwoHi : ℚ := 6931471805600/10^13

def halfIndexLogLo (b : RankinBox) : ℚ := q7 (RankinBox.lna1e7 b)-logTwoHi-1/10^12
def halfIndexLogHi (b : RankinBox) : ℚ := q7 (RankinBox.lnb1e7 b)-logTwoLo
noncomputable def indexSecondLog (t : ℕ) : ℚ := (t:ℚ)/10^11

theorem log_two_bounds : (logTwoLo:ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (logTwoHi:ℝ) := by
  have h₁ : expHi16 logTwoLo ≤ 2 := by decide +kernel
  have h₂ : 2 ≤ expLo16 logTwoHi := by decide +kernel
  have hlo := (exp_enclosure16 (r:=logTwoLo) (by decide +kernel) (by decide +kernel)).2
  have hhi := (exp_enclosure16 (r:=logTwoHi) (by decide +kernel) (by decide +kernel)).1
  exact ⟨(Real.le_log_iff_exp_le (by norm_num)).mpr (hlo.trans (by exact_mod_cast h₁)),
    (Real.log_le_iff_le_exp (by norm_num)).mpr ((by exact_mod_cast h₂ : (2:ℝ) ≤ expLo16 logTwoHi).trans hhi)⟩

/-- The loss in taking the integer half-index fits inside the endpoint allowance. -/
theorem half_index_log_bounds {n : ℕ} (hn : 10^25 ≤ n) :
    Real.log (n:ℝ)-Real.log 2-1/10^12 ≤ Real.log ((n/2:ℕ):ℝ) ∧
      Real.log ((n/2:ℕ):ℝ) ≤ Real.log (n:ℝ)-Real.log 2 := by
  let e : ℝ := 1/10^12
  have hnR : (10:ℝ)^25 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith only [hnR]
  have hk₀ : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+2 := by exact_mod_cast (show n ≤ 2*(n/2)+2 by omega)
  have hk₁ : (2:ℝ)*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have hk : 0 < ((n/2:ℕ):ℝ) := by linarith only [hk₀,hnR]
  have hdec : Real.exp (-e) ≤ 1-e/2 := by
    rw [Real.exp_neg,← one_div]
    apply (div_le_iff₀ (Real.exp_pos e)).mpr
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp e)
      (show 0 ≤ 1-e/2 by norm_num [e])
    norm_num [e] at h ⊢
    linarith only [h]
  constructor
  · apply (Real.le_log_iff_exp_le hk).mpr
    change Real.exp (Real.log (n:ℝ)-Real.log 2-e) ≤ ((n/2:ℕ):ℝ)
    rw [Real.exp_sub,Real.exp_sub,Real.exp_log hn₀,Real.exp_log (by norm_num : (0:ℝ)<2),
      div_eq_mul_inv ((n:ℝ)/2),div_eq_mul_inv (n:ℝ),← Real.exp_neg]
    have h := mul_le_mul_of_nonneg_left hdec (show 0 ≤ (n:ℝ)*2⁻¹ by positivity)
    have ht : (1:ℝ) ≤ (n:ℝ)*e/4 := by dsimp [e]; linarith only [hnR]
    linarith only [hk₀,h,ht]
  · rw [← Real.log_div hn₀.ne' (by norm_num : (2:ℝ) ≠ 0)]
    exact Real.log_le_log hk (by linarith only [hk₁])

def rankinIndexFactorLo (b : RankinBox) (lo : ℕ) : ℚ :=
  (499999999/10^9:ℚ)*(halfIndexLogLo b+indexSecondLog lo-1)

def checkPrimeLogBox (b : RankinBox) (lo hi : ℕ) : Bool :=
  let A := halfIndexLogLo b
  let B := halfIndexLogHi b
  let a := indexSecondLog lo
  let c := indexSecondLog hi
  decide (a ≤ 16 ∧ c ≤ 16 ∧ 0 ≤ q6 (RankinBox.L1lo b)-A ∧ q6 (RankinBox.L1lo b)-A ≤ 16 ∧
    0 ≤ q6 (RankinBox.L1hi b)-B ∧ q6 (RankinBox.L1hi b)-B ≤ 16 ∧ 0 ≤ A+a-1 ∧
    0 < q6 (RankinBox.L1lo b) ∧ 0 < q6 (RankinBox.L2lo b)) &&
  decide (expHi16 a ≤ A) && decide (B ≤ expLo16 c) &&
  decide (expHi16 (q6 (RankinBox.L1lo b)-A) ≤ A+a-1) && decide (B+c ≤ expLo16 (q6 (RankinBox.L1hi b)-B)) &&
  decide ((496/1000:ℚ)*(q7 (RankinBox.lnb1e7 b))^4*(q6 (RankinBox.ln3b b))^2*(q6 (RankinBox.L2hi b))^4 ≤
    rankinIndexFactorLo b lo*(q6 (RankinBox.L1lo b))^3*(q6 (RankinBox.L3lo b))^2*(q6 (RankinBox.ln2a b))^4)

structure PrimeIndexBoxBounds (b : RankinBox) (lo : ℕ) (n x : ℕ) : Prop where
  log_lower : (q6 (RankinBox.L1lo b):ℝ) ≤ Real.log x
  log_upper : Real.log x ≤ (q6 (RankinBox.L1hi b):ℝ)
  ratio_lower : (rankinIndexFactorLo b lo:ℝ) ≤ (x:ℝ)/n
  scale_test : (496/1000:ℚ)*(q7 (RankinBox.lnb1e7 b))^4*(q6 (RankinBox.ln3b b))^2*(q6 (RankinBox.L2hi b))^4 ≤
    rankinIndexFactorLo b lo*(q6 (RankinBox.L1lo b))^3*(q6 (RankinBox.L3lo b))^2*(q6 (RankinBox.ln2a b))^4

/-- Transfer the endpoint tests to the logarithm of the prime at the half-index. -/
theorem prime_index_of_box {b : RankinBox} {lo hi n x : ℕ}
    (hbox : checkPrimeLogBox b lo hi = true) (hn : 10^25 ≤ n)
    (hL : logEndpoint (RankinBox.lna1e7 b) ≤ Real.log n) (hU : Real.log n ≤ logEndpoint (RankinBox.lnb1e7 b))
    (hp₀ : ((n/2:ℕ):ℝ)*(Real.log ((n/2:ℕ):ℝ)+Real.log (Real.log ((n/2:ℕ):ℝ))-1) ≤ x)
    (hp₁ : (x:ℝ) ≤ ((n/2:ℕ):ℝ)*(Real.log ((n/2:ℕ):ℝ)+Real.log (Real.log ((n/2:ℕ):ℝ)))) :
    PrimeIndexBoxBounds b lo n x := by
  let k : ℝ := ((n/2:ℕ):ℝ)
  let u := Real.log k
  let A := halfIndexLogLo b
  let B := halfIndexLogHi b
  let a := indexSecondLog lo
  let c := indexSecondLog hi
  change k*(u+Real.log u-1) ≤ x at hp₀
  change (x:ℝ) ≤ k*(u+Real.log u) at hp₁
  simp only [checkPrimeLogBox,Bool.and_assoc,Bool.and_eq_true,decide_eq_true_eq] at hbox
  obtain ⟨⟨ha,hc,hlo,hlo',hhi,hhi',hpos,_,_⟩,hA,hB,hC,hD,hscale⟩ := hbox
  have hpos' : 0 ≤ (A:ℝ)+(a:ℝ)-1 := by exact_mod_cast hpos
  have hnR : (10:ℝ)^25 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith only [hnR]
  have hkR : (n:ℝ) ≤ 2*k+2 := by
    change (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+2
    exact_mod_cast (show n ≤ 2*(n/2)+2 by omega)
  have hkRatio : (499999999/10^9:ℝ)*(n:ℝ) ≤ k := by linarith only [hkR,hnR]
  have hk : 0 < k := (mul_pos (by norm_num) hn₀).trans_le hkRatio
  have hLg (m : ℕ) : (q7 m:ℝ) = logEndpoint m := by norm_num [q7,logEndpoint]
  have hhalf := half_index_log_bounds hn
  have huL : (A:ℝ) ≤ u := by
    dsimp [A,halfIndexLogLo]
    push_cast
    rw [hLg]
    linarith only [hL,hhalf.1,log_two_bounds.2]
  have huU : u ≤ (B:ℝ) := by
    dsimp [B,halfIndexLogHi]
    push_cast
    rw [hLg]
    linarith only [hU,hhalf.2,log_two_bounds.1]
  have heL : Real.exp a ≤ u := (exp_enclosure16 (r:=a) (by unfold a indexSecondLog; positivity) ha).2.trans
    ((by exact_mod_cast hA : (expHi16 a:ℝ) ≤ (A:ℝ)).trans huL)
  have heU : u ≤ Real.exp c := huU.trans ((by exact_mod_cast hB : (B:ℝ) ≤ (expLo16 c:ℝ)).trans
    (exp_enclosure16 (r:=c) (by unfold c indexSecondLog; positivity) hc).1)
  have hu : 0 < u := (Real.exp_pos _).trans_le heL
  have hla := (Real.le_log_iff_exp_le hu).mpr heL
  have hlc := (Real.log_le_iff_le_exp hu).mpr heU
  have hCL : Real.exp ((q6 (RankinBox.L1lo b):ℝ)-A) ≤ (A:ℝ)+a-1 := by
    have h := (exp_enclosure16 (r:=q6 (RankinBox.L1lo b)-A) hlo hlo').2
    push_cast at h
    exact h.trans (by exact_mod_cast hC)
  have hDU : (B:ℝ)+c ≤ Real.exp ((q6 (RankinBox.L1hi b):ℝ)-B) := by
    have h := (exp_enclosure16 (r:=q6 (RankinBox.L1hi b)-B) hhi hhi').1
    push_cast at h
    exact (by exact_mod_cast hD : (B:ℝ)+c ≤ (expLo16 (q6 (RankinBox.L1hi b)-B):ℝ)).trans h
  have hxlo : Real.exp (q6 (RankinBox.L1lo b)) ≤ (x:ℝ) := by
    have h := Real.exp_le_exp.mpr huL
    change Real.exp (A:ℝ) ≤ Real.exp (Real.log k) at h
    rw [Real.exp_log hk] at h
    have hmul := mul_le_mul h hCL (Real.exp_pos _).le hk.le
    rw [← Real.exp_add,show (A:ℝ)+((q6 (RankinBox.L1lo b):ℝ)-A)=q6 (RankinBox.L1lo b) by ring] at hmul
    exact hmul.trans ((mul_le_mul_of_nonneg_left (by linarith only [huL,hla]) hk.le).trans hp₀)
  have hxhi : (x:ℝ) ≤ Real.exp (q6 (RankinBox.L1hi b)) := by
    have h := Real.exp_le_exp.mpr huU
    change Real.exp (Real.log k) ≤ Real.exp (B:ℝ) at h
    rw [Real.exp_log hk] at h
    have hsum : u+Real.log u ≤ Real.exp ((q6 (RankinBox.L1hi b):ℝ)-B) :=
      (add_le_add huU hlc).trans hDU
    have hposSum : 0 ≤ u+Real.log u := by linarith only [hpos',huL,hla]
    have hmul := mul_le_mul h hsum hposSum (Real.exp_pos _).le
    rw [← Real.exp_add,show (B:ℝ)+((q6 (RankinBox.L1hi b):ℝ)-B)=q6 (RankinBox.L1hi b) by ring] at hmul
    exact hp₁.trans hmul
  have hx : 0 < (x:ℝ) := (Real.exp_pos _).trans_le hxlo
  refine ⟨(Real.le_log_iff_exp_le hx).mpr hxlo,(Real.log_le_iff_le_exp hx).mpr hxhi,?_,hscale⟩
  apply (le_div_iff₀ hn₀).mpr
  have h := mul_le_mul hkRatio (show (A:ℝ)+a-1 ≤ u+Real.log u-1 by linarith only [huL,hla]) hpos' hk.le
  exact (by simpa only [rankinIndexFactorLo,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_one,
    Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,mul_right_comm] using h :
    (rankinIndexFactorLo b lo:ℝ)*(n:ℝ) ≤ k*(u+Real.log u-1)).trans hp₀

end
end TwinJacobsthal.Pass179
