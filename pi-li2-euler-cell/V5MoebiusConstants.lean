import JacobsthalFormal.ZetaConstantsCertifiedV226

/-! Numerical certification of the manuscript's Möbius-centred constants.
These declarations certify the explicit formulas. Propagation of these new
constants through the zero-free-strip and Perron theorems is not asserted here. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
namespace JacobsthalFormal.V5Transfer
open JacobsthalLean
noncomputable section

def bMoeb : ℝ := Real.log ((29/18:ℝ)*(3+21/Real.exp 1+37/(Real.exp 1)^2))+1
def cMoeb : ℝ := 1+zetaLocalRemainderCoefficientSharp*bMoeb
def dMoeb : ℝ := (4000*cMoeb+4)*bMoeb/Real.log (6/5:ℝ)+160*bMoeb
def eMoeb : ℝ := 2*(4000*cMoeb+dMoeb)+2*Real.exp 1*(1+dMoeb)/Real.pi+6*Real.exp 1/Real.pi
def aMoeb : ℝ := (1+Real.log 4)^2*eMoeb*(Nat.factorial 16:ℝ)*(4000*cMoeb)^16
def CMoeb : ℝ := 5*Real.sqrt aMoeb+9*aMoeb+1280

def evalBMoebUpper : Option NIV := do
  let r ← NIV.frac 25347407699238712 20000000000000000
  let l ← logSmallRatio r
  pure (NIV.add (NIV.add (NIV.add (NIV.ofNat 1)
    (NIV.mul (NIV.ofNat 4) sharpLogTwo)) sharpLogFiveFourths) l)

private theorem evalBMoebUpper_checked :
    evalBMoebUpper.any (fun v => decide (v.hi ≤ 4232676464424*10^6)) = true := by
  decide +kernel

theorem bMoeb_pos : 0 < bMoeb := by
  have hq : 1 < (29/18:ℝ)*(3+21/Real.exp 1+37/(Real.exp 1)^2) := by
    have h1 : 0 ≤ 21/Real.exp 1 := by positivity
    have h2 : 0 ≤ 37/(Real.exp 1)^2 := by positivity
    nlinarith
  have := Real.log_pos hq
  unfold bMoeb
  linarith

theorem bMoeb_upper_precise : bMoeb ≤ (4232676464424/10^12:ℝ) := by
  let q : ℝ := 25347407699238712/1000000000000000
  have he := exp1CertIv_sound.1
  norm_num [Encloses,exp1CertIv,ivScale] at he
  have hq : (29/18:ℝ)*(3+21/Real.exp 1+37/(Real.exp 1)^2) ≤ q := by
    calc
      _ ≤ (29/18:ℝ)*(3+21/(2718281828459029338/10^18:ℝ)+37/(2718281828459029338/10^18:ℝ)^2) := by
        gcongr <;> norm_num at * <;> linarith
      _ ≤ q := by norm_num [q]
  have hx : 0 < (29/18:ℝ)*(3+21/Real.exp 1+37/(Real.exp 1)^2) := by positivity
  have hlog := Real.log_le_log hx hq
  have hc := evalBMoebUpper_checked
  cases hv : evalBMoebUpper with
  | none => simp [hv] at hc
  | some v =>
    have hn : v.hi ≤ 4232676464424*10^6 := by simpa [hv] using hc
    have hd := hv
    unfold evalBMoebUpper at hd
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hd
    obtain ⟨r,hr,l,hl,hv'⟩ := hd
    have hs := encloses_add (encloses_add (encloses_add (encloses_ofNat 1)
      (encloses_mul (encloses_ofNat 4) sharpLogTwo_sound)) sharpLogFiveFourths_sound)
      (encloses_logSmallRatio (encloses_frac hr) hl)
    rw [Option.some.inj hv'] at hs
    norm_num only [Nat.cast_one,Nat.cast_ofNat] at hs
    have hid : 1+4*Real.log 2+Real.log (5/4:ℝ)+
        Real.log (3168425962404839/2500000000000000:ℝ) = Real.log q+1 := by
      have h4 : (4:ℝ)*Real.log 2 = Real.log ((2:ℝ)^4) := by rw [Real.log_pow];norm_num
      rw [h4]
      calc
        _ = (Real.log ((2:ℝ)^4)+Real.log (5/4:ℝ)+
          Real.log (3168425962404839/2500000000000000:ℝ))+1 := by ring
        _ = Real.log q+1 := by
          rw [← Real.log_mul (by positivity) (by positivity),← Real.log_mul (by positivity) (by positivity)]
          congr 2
          norm_num [q]
    rw [hid] at hs
    have hh := hs.2
    change (Real.log q+1)*1000000000000000000 ≤ (v.hi:ℝ) at hh
    have hn' : (v.hi:ℝ) ≤ (4232676464424*10^6:ℝ) := by exact_mod_cast hn
    calc
      bMoeb ≤ Real.log q+1 := add_le_add hlog le_rfl
      _ ≤ (4232676464424*10^6:ℝ)/1000000000000000000 :=
        (le_div_iff₀ (by norm_num : (0:ℝ)<1000000000000000000)).mpr (hh.trans hn')
      _ = (4232676464424/10^12:ℝ) := by norm_num

theorem cMoeb_pos : 0 < cMoeb := by
  unfold cMoeb
  have := bMoeb_pos
  have := zetaLocalRemainderCoefficientSharp_pos
  positivity

theorem cMoeb_upper_precise : cMoeb ≤ (199326367504/10^9:ℝ) := by
  have hk := kSharpIv_sound.2
  norm_num [Encloses,kSharpIv,ivScale] at hk
  have hb := bMoeb_upper_precise
  have hb0 := bMoeb_pos.le
  calc
    cMoeb ≤ 1+(46856018684683846732/10^18:ℝ)*(4232676464424/10^12:ℝ) := by
      unfold cMoeb
      gcongr <;> norm_num at * <;> linarith
    _ ≤ _ := by norm_num

theorem dMoeb_pos : 0 < dMoeb := by
  have := bMoeb_pos
  have := cMoeb_pos
  have : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
  unfold dMoeb
  positivity

theorem dMoeb_upper_precise : dMoeb ≤ (18510573085/1000:ℝ) := by
  have hc := cMoeb_upper_precise
  have hb := bMoeb_upper_precise
  have hb0 := bMoeb_pos.le
  have hc0 := cMoeb_pos.le
  have hl := sharpLogSixFifths_sound.1
  norm_num [Encloses,sharpLogSixFifths,ivScale] at hl
  calc
    dMoeb ≤ (4000*(199326367504/10^9:ℝ)+4)*(4232676464424/10^12:ℝ)/
      (182321556793954618/10^18:ℝ)+160*(4232676464424/10^12:ℝ) := by
        unfold dMoeb
        gcongr <;> norm_num at * <;> linarith
    _ ≤ _ := by norm_num

theorem eMoeb_pos : 0 < eMoeb := by
  have := cMoeb_pos
  have := dMoeb_pos
  have := Real.pi_pos
  unfold eMoeb
  positivity

theorem eMoeb_upper_precise : eMoeb ≤ (70648532123/1000:ℝ) := by
  have hc := cMoeb_upper_precise
  have hd := dMoeb_upper_precise
  have hc0 := cMoeb_pos.le
  have hd0 := dMoeb_pos.le
  have he := exp1CertIv_sound.2
  have hp := piCertIv_sound.1
  norm_num [Encloses,exp1CertIv,piCertIv,ivScale] at he hp
  calc
    eMoeb ≤ 2*(4000*(199326367504/10^9:ℝ)+(18510573085/1000:ℝ))+
      2*(2718281828459131679/10^18:ℝ)*(1+(18510573085/1000:ℝ))/(3141592653589793238/10^18:ℝ)+
      6*(2718281828459131679/10^18:ℝ)/(3141592653589793238/10^18:ℝ) := by
        unfold eMoeb
        gcongr <;> norm_num at * <;> linarith
    _ ≤ _ := by norm_num

theorem aMoeb_upper_precise : aMoeb ≤ (224474321/10^8:ℝ)*(10:ℝ)^116 := by
  have hc := cMoeb_upper_precise
  have he := eMoeb_upper_precise
  have hc0 := cMoeb_pos.le
  have he0 := eMoeb_pos.le
  have hlog2 := sharpLogTwo_sound.2
  norm_num [Encloses,sharpLogTwo,sharpLogEightFifths,sharpLogFiveFourths,
    sharpLogThirtyTwoTwentyFifths,NIV.add,ivScale] at hlog2
  have hlog4 : Real.log 4 ≤ (1386294361119890698/10^18:ℝ) := by
    have h : Real.log (4:ℝ) = 2*Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow];norm_num
    rw [h]
    linarith
  have hlog0 : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
  calc
    aMoeb ≤ (1+(1386294361119890698/10^18:ℝ))^2*(70648532123/1000:ℝ)*
        (Nat.factorial 16:ℝ)*(4000*(199326367504/10^9:ℝ))^16 := by
      unfold aMoeb
      gcongr <;> norm_num at * <;> linarith
    _ ≤ _ := by norm_num [Nat.factorial]

theorem CMoeb_upper : CMoeb ≤ (2020269/10^6:ℝ)*(10:ℝ)^117 := by
  have ha := aMoeb_upper_precise
  have hs : Real.sqrt aMoeb ≤ (2:ℝ)*10^58 := by
    have ha' : aMoeb ≤ ((2:ℝ)*10^58)^2 := ha.trans (by norm_num)
    have h := Real.sqrt_le_sqrt ha'
    rwa [Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity)] at h
  unfold CMoeb
  linarith

theorem displayed_moebius_constants :
    bMoeb ≤ (4232677/10^6:ℝ) ∧ cMoeb ≤ (199326368/10^6:ℝ) ∧
    dMoeb ≤ (1851058*10:ℝ) ∧ eMoeb ≤ (7064854*10:ℝ) ∧
    aMoeb ≤ (2244744/10^6:ℝ)*(10:ℝ)^116 ∧
    CMoeb ≤ (2020269/10^6:ℝ)*(10:ℝ)^117 := by
  refine ⟨?_,?_,?_,?_,?_,CMoeb_upper⟩
  · linarith [bMoeb_upper_precise]
  · linarith [cMoeb_upper_precise]
  · linarith [dMoeb_upper_precise]
  · linarith [eMoeb_upper_precise]
  · linarith [aMoeb_upper_precise]

/-- Cross-multiplied improvement; no division by an uncertified sign. -/
theorem pass06_reduction_over_4931_42 :
    (493142/100:ℝ)*CMoeb < primeThetaLogDecayConstantSharp := by
  have ho := a0Sharp120Iv_sound.1
  norm_num [Encloses,a0Sharp120Iv,ivScale] at ho
  have hn := CMoeb_upper
  have hs := Real.sqrt_nonneg mangoldtLogDecayConstantSharp
  unfold primeThetaLogDecayConstantSharp
  linarith

end
end JacobsthalFormal.V5Transfer
