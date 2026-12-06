import JacobsthalFormal.FastSharpLogV226
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import V6AdaptiveContinuation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

namespace JacobsthalFormal.V6Transfer
noncomputable section
set_option maxHeartbeats 1000000

def adaptiveEnvelope (t : ℝ) : ℝ :=
  Real.log ((15/Real.pi^2)*Real.sqrt ((27/10)*|t|+77))

theorem rpow_three_half {x : ℝ} (hx : 0<x) : x^(3/2:ℝ)=x*Real.sqrt x := by
  rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hx,Real.rpow_one,←Real.sqrt_eq_rpow]

theorem adaptiveOuterBound_nonneg (t : ℝ) : 0≤adaptiveOuterBound t := by
  exact (norm_nonneg _).trans (zetaPoleRemoved_disk_upper_adaptive t
    (Metric.mem_closedBall_self (by norm_num)))

def adaptiveRationalBound (n : ℕ) (ln un lp up t : ℝ) : ℝ :=
  (t+5/2)*(2*un-1)+up+(t+5/2)/(2*lp)+
    (t+5/2)*(t+7/2)*(t+9/2)/(18*n*ln)

theorem adaptiveRationalBound_sound {n : ℕ} (hn : 1≤n) {t ln un lp up : ℝ}
    (ht : 0≤t) (hln : 0<ln) (hlp : 0<lp)
    (hnl : ln≤Real.sqrt n) (hnu : Real.sqrt n≤un)
    (hpl : lp≤Real.sqrt (n+1)) (hpu : Real.sqrt (n+1)≤up) :
    adaptiveOuterBoundAt n t≤adaptiveRationalBound n ln un lp up t := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  unfold adaptiveOuterBoundAt adaptiveRationalBound
  rw [abs_of_nonneg ht,rpow_three_half hn0,mul_assoc (18:ℝ) (n:ℝ) ln]
  have hn1 : 1≤Real.sqrt (n:ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤n by exact_mod_cast hn)
  gcongr

theorem adaptiveOuterBound_large {t : ℝ} (ht : 80≤t) :
    adaptiveOuterBound t≤(1633/1000)*t*Real.sqrt t := by
  let n := adaptiveCutoff t
  let v := Real.sqrt t
  have ht0 : 0<t := by linarith
  have hv0 : 0<v := Real.sqrt_pos.mpr ht0
  have hv : v^2=t := Real.sq_sqrt ht0.le
  have hn2 : 2≤n := adaptiveCutoff_ge_two t
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn := adaptiveCutoff_bounds t
  rw [abs_of_nonneg ht0.le] at hn
  change 2*(t+5)/7<(n:ℝ) ∧ (n:ℝ)≤(2*t+17)/7 at hn
  have hnl : (2/7:ℝ)*t≤n := by linarith only [hn.1]
  have hnu : (n:ℝ)≤(177/560)*t := by linarith only [hn.2,ht]
  have hsn := Real.sq_sqrt hn0.le
  have hsp := Real.sq_sqrt (show 0≤(n:ℝ)+1 by positivity)
  have hsn0 := Real.sqrt_nonneg (n:ℝ)
  have hsp0 := Real.sqrt_nonneg ((n:ℝ)+1)
  have hsnl : v/2≤Real.sqrt (n:ℝ) := by nlinarith only [hsn,hv,hnl,hsn0,hv0]
  have hsnu : Real.sqrt (n:ℝ)≤(9/16)*v := by nlinarith only [hsn,hv,hnu,hsn0,hv0]
  have hspl : v/2≤Real.sqrt ((n:ℝ)+1) := by nlinarith only [hsp,hv,hnl,hsp0,hv0]
  have hspu : Real.sqrt ((n:ℝ)+1)≤(7/12)*v := by nlinarith only [hsp,hv,hnu,hsp0,hv0,ht]
  have hA : t+5/2≤(33/32)*t := by linarith only [ht]
  have hB : t+7/2≤(167/160)*t := by linarith only [ht]
  have hC : t+9/2≤(169/160)*t := by linarith only [ht]
  have hfirst : (t+5/2)*(2*Real.sqrt (n:ℝ)-1)≤(297/256)*t*v := by
    calc
      _ ≤ (t+5/2)*(2*Real.sqrt (n:ℝ)) := by gcongr;linarith
      _ ≤ ((33/32)*t)*(2*((9/16)*v)) := by gcongr
      _ = _ := by ring
  have hsecond : Real.sqrt ((n:ℝ)+1)≤(7/960)*t*v := by
    apply hspu.trans
    nlinarith only [ht,hv0]
  have hthird : (t+5/2)/(2*Real.sqrt ((n:ℝ)+1))≤(33/2560)*t*v := by
    have hden : 0<2*Real.sqrt ((n:ℝ)+1) := by positivity
    have hh : (t+5/2)/(2*Real.sqrt ((n:ℝ)+1))≤((33/32)*t)/v := by
      apply le_trans (div_le_div_of_nonneg_right hA hden.le)
      apply div_le_div_of_nonneg_left (by positivity) hv0
      linarith only [hspl]
    have he : ((33/32)*t)/v=(33/32)*v := by
      apply (div_eq_iff hv0.ne').mpr
      nlinarith only [hv]
    rw [he] at hh
    apply hh.trans
    nlinarith only [ht,hv0]
  let q : ℝ := (7/18)*(33/32)*(167/160)*(169/160)
  have hfourth : (t+5/2)*(t+7/2)*(t+9/2)/(18*(n:ℝ)^(3/2:ℝ))≤q*t*v := by
    rw [rpow_three_half hn0]
    have hden : (18/7)*t*v≤18*((n:ℝ)*Real.sqrt (n:ℝ)) := by
      calc
        _ = 18*(((2/7)*t)*(v/2)) := by ring
        _ ≤ _ := by gcongr
    have hnum : (t+5/2)*(t+7/2)*(t+9/2)≤
        (((33/32)*t)*((167/160)*t)*((169/160)*t)) := by gcongr
    apply le_trans (div_le_div_of_nonneg_right hnum (by positivity))
    apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<(18/7)*t*v) hden)
    have he : (((33/32)*t)*((167/160)*t)*((169/160)*t))/((18/7)*t*v)=q*t*v := by
      apply (div_eq_iff (by positivity : (18/7)*t*v≠0)).mpr
      dsimp [q]
      nlinarith only [show t^2*v^2=t^3 by rw [hv];ring]
    exact he.le
  have hcoeff : (297/256:ℝ)+7/960+33/2560+q≤1633/1000 := by norm_num [q]
  have hfinal := mul_le_mul_of_nonneg_right hcoeff (show 0≤t*v by positivity)
  unfold adaptiveOuterBound adaptiveOuterBoundAt
  rw [abs_of_nonneg ht0.le]
  change (t+5/2)*(2*Real.sqrt (n:ℝ)-1)+Real.sqrt ((n:ℝ)+1)+
    (t+5/2)/(2*Real.sqrt ((n:ℝ)+1))+
    (t+5/2)*(t+7/2)*(t+9/2)/(18*(n:ℝ)^(3/2:ℝ))≤(1633/1000)*t*v
  linarith only [hfirst,hsecond,hthird,hfourth,hfinal]

-- BEGIN GENERATED ADAPTIVE CERTIFICATES
private theorem adaptive_fixed_02 {t : ℝ} (ht : t∈Set.Icc 0 2) :
    (adaptiveOuterBoundAt 2 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-0 := by linarith only [ht.1]
  have hright : 0≤2-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=2) (by norm_num) ht0
    (ln:=(1414213/1000000:ℝ)) (un:=(707107/500000:ℝ)) (lp:=(34641/20000:ℝ)) (up:=(1732051/1000000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 2 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=2) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 2 (1414213/1000000:ℝ) (707107/500000:ℝ) (34641/20000:ℝ) (1732051/1000000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 2 (1414213/1000000:ℝ) (707107/500000:ℝ) (34641/20000:ℝ) (1732051/1000000:ℝ) t)^2 =
        (38851035521011913324457810577526951/153599734607653114629696000000000000:ℝ)*(t-0)^0*(2-t)^6 + (426901162889435169275918656793429/1873167495215281885728000000000000:ℝ)*(t-0)^1*(2-t)^5 + (24919819632066603863756120701511569/17066637178628123847744000000000000:ℝ)*(t-0)^2*(2-t)^4 + (336926429828194978021456414558585931/38399933651913278657424000000000000:ℝ)*(t-0)^3*(2-t)^3 + (2458854094160545451599824596729113961/153599734607653114629696000000000000:ℝ)*(t-0)^4*(2-t)^2 + (4064797892970115481291139507087709/341332743572562476954880000000000:ℝ)*(t-0)^5*(2-t)^1 + (6047258036198873615424398427908999/1896293019847569316416000000000000:ℝ)*(t-0)^6*(2-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_03 {t : ℝ} (ht : t∈Set.Icc 2 (11/2:ℝ)) :
    (adaptiveOuterBoundAt 3 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-2 := by linarith only [ht.1]
  have hright : 0≤(11/2:ℝ)-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=3) (by norm_num) ht0
    (ln:=(34641/20000:ℝ)) (un:=(1732051/1000000:ℝ)) (lp:=2) (up:=(2000001/1000000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 3 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=3) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 3 (34641/20000:ℝ) (1732051/1000000:ℝ) 2 (2000001/1000000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 3 (34641/20000:ℝ) (1732051/1000000:ℝ) 2 (2000001/1000000:ℝ) t)^2 =
        (4269346832957288307959/49633125592067226562500:ℝ)*(t-2)^0*((11/2:ℝ)-t)^6 + (4227838824917649724597639/4466981303286050390625000:ℝ)*(t-2)^1*((11/2:ℝ)-t)^5 + (6329095151739172491212111399/1608113269182978140625000000:ℝ)*(t-2)^2*((11/2:ℝ)-t)^4 + (3225643023335481508713594299/402028317295744535156250000:ℝ)*(t-2)^3*((11/2:ℝ)-t)^3 + (6932032388046674452836944797/804056634591489070312500000:ℝ)*(t-2)^4*((11/2:ℝ)-t)^2 + (209858661019937139289571461/44669813032860503906250000:ℝ)*(t-2)^5*((11/2:ℝ)-t)^1 + (20343645373421968050249719/19853250236826890625000000:ℝ)*(t-2)^6*((11/2:ℝ)-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_04 {t : ℝ} (ht : t∈Set.Icc (11/2:ℝ) 9) :
    (adaptiveOuterBoundAt 4 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-(11/2:ℝ) := by linarith only [ht.1]
  have hright : 0≤9-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=4) (by norm_num) ht0
    (ln:=2) (un:=(2000001/1000000:ℝ)) (lp:=(2236067/1000000:ℝ)) (up:=(559017/250000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 4 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=4) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 4 2 (2000001/1000000:ℝ) (2236067/1000000:ℝ) (559017/250000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 4 2 (2000001/1000000:ℝ) (2236067/1000000:ℝ) (559017/250000:ℝ) t)^2 =
        (556145105390091538934844351/574457505562599961914062500:ℝ)*(t-(11/2:ℝ))^0*(9-t)^6 + (75238892078938972199863148461/10340235100126799314453125000:ℝ)*(t-(11/2:ℝ))^1*(9-t)^5 + (16696815825459964225108841539679/744496927209129550640625000000:ℝ)*(t-(11/2:ℝ))^2*(9-t)^4 + (13518763550068439190919892312983/372248463604564775320312500000:ℝ)*(t-(11/2:ℝ))^3*(9-t)^3 + (12142975778117446979916910189777/372248463604564775320312500000:ℝ)*(t-(11/2:ℝ))^4*(9-t)^2 + (425356087549194565481423094971/27573960267004798171875000000:ℝ)*(t-(11/2:ℝ))^5*(9-t)^1 + (110408609964159168707580990239/36765280356006397562500000000:ℝ)*(t-(11/2:ℝ))^6*(9-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_05 {t : ℝ} (ht : t∈Set.Icc 9 (25/2:ℝ)) :
    (adaptiveOuterBoundAt 5 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-9 := by linarith only [ht.1]
  have hright : 0≤(25/2:ℝ)-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=5) (by norm_num) ht0
    (ln:=(2236067/1000000:ℝ)) (un:=(559017/250000:ℝ)) (lp:=(2449489/1000000:ℝ)) (up:=(244949/100000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 5 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=5) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 5 (2236067/1000000:ℝ) (559017/250000:ℝ) (2449489/1000000:ℝ) (244949/100000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 5 (2236067/1000000:ℝ) (559017/250000:ℝ) (2449489/1000000:ℝ) (244949/100000:ℝ) t)^2 =
        (40129097337858032088900046600860793345799/13786971771976985549424752760472656250000:ℝ)*(t-9)^0*((25/2:ℝ)-t)^6 + (415983924262397282273780193954511636155209/20680457657965478324137129140708984375000:ℝ)*(t-9)^1*((25/2:ℝ)-t)^5 + (64255597740349407471886735478745324985632929/1116744713530135829503404973598285156250000:ℝ)*(t-9)^2*((25/2:ℝ)-t)^4 + (24349553626334404647908761678036951190978309/279186178382533957375851243399571289062500:ℝ)*(t-9)^3*((25/2:ℝ)-t)^3 + (82526921147779466558916625138067608986609209/1116744713530135829503404973598285156250000:ℝ)*(t-9)^4*((25/2:ℝ)-t)^2 + (1235602687518668200473960223665776914272077/37224823784337860983446832453276171875000:ℝ)*(t-9)^5*((25/2:ℝ)-t)^1 + (30650771976018183484808024185253699160911/4963309837911714797792910993770156250000:ℝ)*(t-9)^6*((25/2:ℝ)-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_06 {t : ℝ} (ht : t∈Set.Icc (25/2:ℝ) 16) :
    (adaptiveOuterBoundAt 6 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-(25/2:ℝ) := by linarith only [ht.1]
  have hright : 0≤16-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=6) (by norm_num) ht0
    (ln:=(2449489/1000000:ℝ)) (un:=(244949/100000:ℝ)) (lp:=(2645751/1000000:ℝ)) (up:=(330719/125000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 6 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=6) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 6 (2449489/1000000:ℝ) (244949/100000:ℝ) (2645751/1000000:ℝ) (330719/125000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 6 (2449489/1000000:ℝ) (244949/100000:ℝ) (2645751/1000000:ℝ) (330719/125000:ℝ) t)^2 =
        (262544362402593230964802033129469390794559/43428988839784203513408821401133789062500:ℝ)*(t-(25/2:ℝ))^0*(16-t)^6 + (5242738919396828660120117663865823144859797/130286966519352610540226464203401367187500:ℝ)*(t-(25/2:ℝ))^1*(16-t)^5 + (34767738071255304792544470687419774120141947/312688719646446265296543514088163281250000:ℝ)*(t-(25/2:ℝ))^2*(16-t)^4 + (12762107058272385666689691969296952225837289/78172179911611566324135878522040820312500:ℝ)*(t-(25/2:ℝ))^3*(16-t)^3 + (21003805229576779217092787594758687255009271/156344359823223132648271757044081640625000:ℝ)*(t-(25/2:ℝ))^4*(16-t)^2 + (3827044870016029585920862575407003903034331/65143483259676305270113232101700683593750:ℝ)*(t-(25/2:ℝ))^5*(16-t)^1 + (1852858115558701201369083007680597189831191/173715955359136814053635285604535156250000:ℝ)*(t-(25/2:ℝ))^6*(16-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_07 {t : ℝ} (ht : t∈Set.Icc 16 (39/2:ℝ)) :
    (adaptiveOuterBoundAt 7 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-16 := by linarith only [ht.1]
  have hright : 0≤(39/2:ℝ)-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=7) (by norm_num) ht0
    (ln:=(2645751/1000000:ℝ)) (un:=(330719/125000:ℝ)) (lp:=(2828427/1000000:ℝ)) (up:=(707107/250000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 7 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=7) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 7 (2645751/1000000:ℝ) (330719/125000:ℝ) (2828427/1000000:ℝ) (707107/250000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 7 (2645751/1000000:ℝ) (330719/125000:ℝ) (2828427/1000000:ℝ) (707107/250000:ℝ) t)^2 =
        (67540708440073104284662023019082374858199/6433927607078743644809930611836914062500:ℝ)*(t-16)^0*((39/2:ℝ)-t)^6 + (132016809336411225960988100282051923775869/1930178282123623093442979183551074218750:ℝ)*(t-16)^1*((39/2:ℝ)-t)^5 + (10725660529154712609915000832485381721325369/57905348463708692803289375506532226562500:ℝ)*(t-16)^2*((39/2:ℝ)-t)^4 + (3863490584749418890673301366046885908316649/14476337115927173200822343876633056640625:ℝ)*(t-16)^3*((39/2:ℝ)-t)^3 + (12494601764644592399891972470799609598751409/57905348463708692803289375506532226562500:ℝ)*(t-16)^4*((39/2:ℝ)-t)^2 + (895769677708343118002681455991795809827817/9650891410618115467214895917755371093750:ℝ)*(t-16)^5*((39/2:ℝ)-t)^1 + (106772832725534093356970034168682612412111/6433927607078743644809930611836914062500:ℝ)*(t-16)^6*((39/2:ℝ)-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_08 {t : ℝ} (ht : t∈Set.Icc (39/2:ℝ) 23) :
    (adaptiveOuterBoundAt 8 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-(39/2:ℝ) := by linarith only [ht.1]
  have hright : 0≤23-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=8) (by norm_num) ht0
    (ln:=(2828427/1000000:ℝ)) (un:=(707107/250000:ℝ)) (lp:=3) (up:=(3000001/1000000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 8 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=8) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 8 (2828427/1000000:ℝ) (707107/250000:ℝ) 3 (3000001/1000000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 8 (2828427/1000000:ℝ) (707107/250000:ℝ) 3 (3000001/1000000:ℝ) t)^2 =
        (2169104313656528828073362400671/132355113325103323265625000000:ℝ)*(t-(39/2:ℝ))^0*(23-t)^6 + (4181341372066609869365816021839/39706533997530996979687500000:ℝ)*(t-(39/2:ℝ))^1*(23-t)^5 + (335260234703599291277757161142881/1191196019925929909390625000000:ℝ)*(t-(39/2:ℝ))^2*(23-t)^4 + (119262825264816627446662111285151/297799004981482477347656250000:ℝ)*(t-(39/2:ℝ))^3*(23-t)^3 + (381158870841158563456930751025641/1191196019925929909390625000000:ℝ)*(t-(39/2:ℝ))^4*(23-t)^2 + (27022486886773902850172329593563/198532669987654984898437500000:ℝ)*(t-(39/2:ℝ))^5*(23-t)^1 + (3187267999279612347228747731399/132355113325103323265625000000:ℝ)*(t-(39/2:ℝ))^6*(23-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_09 {t : ℝ} (ht : t∈Set.Icc 23 (53/2:ℝ)) :
    (adaptiveOuterBoundAt 9 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-23 := by linarith only [ht.1]
  have hright : 0≤(53/2:ℝ)-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=9) (by norm_num) ht0
    (ln:=3) (un:=(3000001/1000000:ℝ)) (lp:=(3162277/1000000:ℝ)) (up:=(1581139/500000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 9 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=9) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 9 3 (3000001/1000000:ℝ) (3162277/1000000:ℝ) (1581139/500000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 9 3 (3000001/1000000:ℝ) (3162277/1000000:ℝ) (1581139/500000:ℝ) t)^2 =
        (2874886555117596776364899864879471/120608557298887810248140625000000:ℝ)*(t-23)^0*((53/2:ℝ)-t)^6 + (13720109521447229730600544363809209/90456417974165857686105468750000:ℝ)*(t-23)^1*((53/2:ℝ)-t)^5 + (217970322296409841791214112469555313/542738507844995146116632812500000:ℝ)*(t-23)^2*((53/2:ℝ)-t)^4 + (153700185926067652377683086742910551/271369253922497573058316406250000:ℝ)*(t-23)^3*((53/2:ℝ)-t)^3 + (487055989222644554400585835591514351/1085477015689990292233265625000000:ℝ)*(t-23)^4*((53/2:ℝ)-t)^2 + (1070361560515138024366285562953039/5653526123385366105381591796875:ℝ)*(t-23)^5*((53/2:ℝ)-t)^1 + (62640382245415128993500239502684/1884508707795122035127197265625:ℝ)*(t-23)^6*((53/2:ℝ)-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_10 {t : ℝ} (ht : t∈Set.Icc (53/2:ℝ) 30) :
    (adaptiveOuterBoundAt 10 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-(53/2:ℝ) := by linarith only [ht.1]
  have hright : 0≤30-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=10) (by norm_num) ht0
    (ln:=(3162277/1000000:ℝ)) (un:=(1581139/500000:ℝ)) (lp:=(207289/62500:ℝ)) (up:=(26533/8000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 10 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=10) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 10 (3162277/1000000:ℝ) (1581139/500000:ℝ) (207289/62500:ℝ) (26533/8000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 10 (3162277/1000000:ℝ) (1581139/500000:ℝ) (207289/62500:ℝ) (26533/8000:ℝ) t)^2 =
        (234293433137066268950960662700465197371719/7108911490389493378156826349515625000000:ℝ)*(t-(53/2:ℝ))^0*(30-t)^6 + (2220130800356668626316662860237079867179449/10663367235584240067235239524273437500000:ℝ)*(t-(53/2:ℝ))^1*(30-t)^5 + (35025908008027132629503000034806043306766841/63980203413505440403411437145640625000000:ℝ)*(t-(53/2:ℝ))^2*(30-t)^4 + (12266677847509012608635950137615272930802461/15995050853376360100852859286410156250000:ℝ)*(t-(53/2:ℝ))^3*(30-t)^3 + (38622602603099974877173732141474830714613361/63980203413505440403411437145640625000000:ℝ)*(t-(53/2:ℝ))^4*(30-t)^2 + (539887143043658835136887174983442804311797/2132673447116848013447047904854687500000:ℝ)*(t-(53/2:ℝ))^5*(30-t)^1 + (12564261229579009992766558925785752257399/284356459615579735126273053980625000000:ℝ)*(t-(53/2:ℝ))^6*(30-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_11 {t : ℝ} (ht : t∈Set.Icc 30 (67/2:ℝ)) :
    (adaptiveOuterBoundAt 11 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-30 := by linarith only [ht.1]
  have hright : 0≤(67/2:ℝ)-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=11) (by norm_num) ht0
    (ln:=(207289/62500:ℝ)) (un:=(26533/8000:ℝ)) (lp:=(3464101/1000000:ℝ)) (up:=(1732051/500000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 11 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=11) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 11 (207289/62500:ℝ) (26533/8000:ℝ) (3464101/1000000:ℝ) (1732051/500000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 11 (207289/62500:ℝ) (26533/8000:ℝ) (3464101/1000000:ℝ) (1732051/500000:ℝ) t)^2 =
        (45279667489310464706955797472592471244358599/1032214012791180020524195609979390625000000:ℝ)*(t-30)^0*((67/2:ℝ)-t)^6 + (106666280255349658432440123197265700967195629/387080254796692507696573353742271484375000:ℝ)*(t-30)^1*((67/2:ℝ)-t)^5 + (669494222556599461571782049969533478662067399/928992611512062018471776048981451562500000:ℝ)*(t-30)^2*((67/2:ℝ)-t)^4 + (218294332987698969669680973427230033360793/217359057443159105866115126107031250000:ℝ)*(t-30)^3*((67/2:ℝ)-t)^3 + (1461431045794946989039279250834925162199574923/1857985223024124036943552097962903125000000:ℝ)*(t-30)^4*((67/2:ℝ)-t)^2 + (84709087810432760397510775726144954085818211/258053503197795005131048902494847656250000:ℝ)*(t-30)^5*((67/2:ℝ)-t)^1 + (1635195048492388132183045903115007391434159/28672611466421667236783211388316406250000:ℝ)*(t-30)^6*((67/2:ℝ)-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_12 {t : ℝ} (ht : t∈Set.Icc (67/2:ℝ) 37) :
    (adaptiveOuterBoundAt 12 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-(67/2:ℝ) := by linarith only [ht.1]
  have hright : 0≤37-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=12) (by norm_num) ht0
    (ln:=(3464101/1000000:ℝ)) (un:=(1732051/500000:ℝ)) (lp:=(3605551/1000000:ℝ)) (up:=(225347/62500:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 12 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=12) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 12 (3464101/1000000:ℝ) (1732051/500000:ℝ) (3605551/1000000:ℝ) (225347/62500:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 12 (3464101/1000000:ℝ) (1732051/500000:ℝ) (3605551/1000000:ℝ) (225347/62500:ℝ) t)^2 =
        (2285571202845272503063573452671476149776804/40326931664370807271630651133457275390625:ℝ)*(t-(67/2:ℝ))^0*(37-t)^6 + (128643832537110281160374425904685425091019214/362942384979337265444675860201115478515625:ℝ)*(t-(67/2:ℝ))^1*(37-t)^5 + (48236950603892349853387978048704178342384162199/52263703437024566224033323868960628906250000:ℝ)*(t-(67/2:ℝ))^2*(37-t)^4 + (16735214451676169487486560070725106868764685079/13065925859256141556008330967240157226562500:ℝ)*(t-(67/2:ℝ))^3*(37-t)^3 + (26108129406262161820474996620199605661076423077/26131851718512283112016661934480314453125000:ℝ)*(t-(67/2:ℝ))^4*(37-t)^2 + (4466416244051358471678266182355580465801793/10753848443832215272434840302255273437500:ℝ)*(t-(67/2:ℝ))^5*(37-t)^1 + (206147755801624249401485434015636254996679/2867692918355257405982624080601406250000:ℝ)*(t-(67/2:ℝ))^6*(37-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_13 {t : ℝ} (ht : t∈Set.Icc 37 (81/2:ℝ)) :
    (adaptiveOuterBoundAt 13 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-37 := by linarith only [ht.1]
  have hright : 0≤(81/2:ℝ)-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=13) (by norm_num) ht0
    (ln:=(3605551/1000000:ℝ)) (un:=(225347/62500:ℝ)) (lp:=(3741657/1000000:ℝ)) (up:=(1870829/500000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 13 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=13) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 13 (3605551/1000000:ℝ) (225347/62500:ℝ) (3741657/1000000:ℝ) (1870829/500000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 13 (3605551/1000000:ℝ) (225347/62500:ℝ) (3741657/1000000:ℝ) (1870829/500000:ℝ) t)^2 =
        (1010649104810041556016364108973189943752665391/14135338441226710456028510812278785156250000:ℝ)*(t-37)^0*((81/2:ℝ)-t)^6 + (9446223823494431569968629343214450895521214111/21203007661840065684042766218418177734375000:ℝ)*(t-37)^1*((81/2:ℝ)-t)^5 + (147061434982480416434155447885809673494524103449/127218045971040394104256597310509066406250000:ℝ)*(t-37)^2*((81/2:ℝ)-t)^4 + (50846103168535184960873493391201435850107084379/31804511492760098526064149327627266601562500:ℝ)*(t-37)^3*((81/2:ℝ)-t)^3 + (158119913267387594303811349340146131058803410729/127218045971040394104256597310509066406250000:ℝ)*(t-37)^4*((81/2:ℝ)-t)^2 + (8701281937436059531487244452404708630999433/16894826822183319270153598580412890625000:ℝ)*(t-37)^5*((81/2:ℝ)-t)^1 + (50245414364987736198141979910768403190577111/565413537649068418241140432491151406250000:ℝ)*(t-37)^6*((81/2:ℝ)-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_14 {t : ℝ} (ht : t∈Set.Icc (81/2:ℝ) 44) :
    (adaptiveOuterBoundAt 14 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-(81/2:ℝ) := by linarith only [ht.1]
  have hright : 0≤44-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=14) (by norm_num) ht0
    (ln:=(3741657/1000000:ℝ)) (un:=(1870829/500000:ℝ)) (lp:=(3872983/1000000:ℝ)) (up:=(484123/125000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 14 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=14) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 14 (3741657/1000000:ℝ) (1870829/500000:ℝ) (3872983/1000000:ℝ) (484123/125000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 14 (3741657/1000000:ℝ) (1870829/500000:ℝ) (3872983/1000000:ℝ) (484123/125000:ℝ) t)^2 =
        (104560787225901353141253057346841233821058439/1182234124302986420788917650554063476562500:ℝ)*(t-(81/2:ℝ))^0*(44-t)^6 + (5845988756705783063364954511903202394703924027/10640107118726877787100258854986571289062500:ℝ)*(t-(81/2:ℝ))^1*(44-t)^5 + (544459629690442801396912371290895355414024364639/383043856274167600335609318779516566406250000:ℝ)*(t-(81/2:ℝ))^2*(44-t)^4 + (187705367747126716550279387249689637125317123389/95760964068541900083902329694879141601562500:ℝ)*(t-(81/2:ℝ))^3*(44-t)^3 + (291047850728800953714217165982764730449488964507/191521928137083800167804659389758283203125000:ℝ)*(t-(81/2:ℝ))^4*(44-t)^2 + (39932548202799029663392956273953789085604103/63586297522272178010559315866453613281250:ℝ)*(t-(81/2:ℝ))^5*(44-t)^1 + (4599745551499581677618368403125495454584849679/42560428474907511148401035419946285156250000:ℝ)*(t-(81/2:ℝ))^6*(44-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_15 {t : ℝ} (ht : t∈Set.Icc 44 (95/2:ℝ)) :
    (adaptiveOuterBoundAt 15 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-44 := by linarith only [ht.1]
  have hright : 0≤(95/2:ℝ)-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=15) (by norm_num) ht0
    (ln:=(3872983/1000000:ℝ)) (un:=(484123/125000:ℝ)) (lp:=4) (up:=(4000001/1000000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 15 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=15) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 15 (3872983/1000000:ℝ) (484123/125000:ℝ) 4 (4000001/1000000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 15 (3872983/1000000:ℝ) (484123/125000:ℝ) 4 (4000001/1000000:ℝ) t)^2 =
        (240372909792536431558880610941879/2233492335069531053765625000000:ℝ)*(t-44)^0*((95/2:ℝ)-t)^6 + (2234119975263389782821493742547923/3350238502604296580648437500000:ℝ)*(t-44)^1*((95/2:ℝ)-t)^5 + (34591913366321027813050014129467561/20101431015625779483890625000000:ℝ)*(t-44)^2*((95/2:ℝ)-t)^4 + (290163156681856582003382496552031/122569701314791338316406250000:ℝ)*(t-44)^3*((95/2:ℝ)-t)^3 + (36805576235575657303643745602515601/20101431015625779483890625000000:ℝ)*(t-44)^4*((95/2:ℝ)-t)^2 + (505835640766127461111936671124199/670047700520859316129687500000:ℝ)*(t-44)^5*((95/2:ℝ)-t)^1 + (289522329108496969790900754787391/2233492335069531053765625000000:ℝ)*(t-44)^6*((95/2:ℝ)-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_16 {t : ℝ} (ht : t∈Set.Icc (95/2:ℝ) 51) :
    (adaptiveOuterBoundAt 16 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-(95/2:ℝ) := by linarith only [ht.1]
  have hright : 0≤51-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=16) (by norm_num) ht0
    (ln:=4) (un:=(4000001/1000000:ℝ)) (lp:=(824621/200000:ℝ)) (up:=(2061553/500000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 16 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=16) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 16 4 (4000001/1000000:ℝ) (824621/200000:ℝ) (2061553/500000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 16 4 (4000001/1000000:ℝ) (824621/200000:ℝ) (2061553/500000:ℝ) t)^2 =
        (363220745263615957508362777679/2812545552729023753906250000:ℝ)*(t-(95/2:ℝ))^0*(51-t)^6 + (107791296306345254379707709781/135002186530993140187500000:ℝ)*(t-(95/2:ℝ))^1*(51-t)^5 + (832697128576551003294618832849469/405006559592979420562500000000:ℝ)*(t-(95/2:ℝ))^2*(51-t)^4 + (2286216439794100083147760080382417/810013119185958841125000000000:ℝ)*(t-(95/2:ℝ))^3*(51-t)^3 + (14117161391682818584264555978969619/6480104953487670729000000000000:ℝ)*(t-(95/2:ℝ))^4*(51-t)^2 + (1936332166434543215740089791945789/2160034984495890243000000000000:ℝ)*(t-(95/2:ℝ))^5*(51-t)^1 + (442459639770268948867375720576559/2880046645994520324000000000000:ℝ)*(t-(95/2:ℝ))^6*(51-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_17 {t : ℝ} (ht : t∈Set.Icc 51 (109/2:ℝ)) :
    (adaptiveOuterBoundAt 17 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-51 := by linarith only [ht.1]
  have hright : 0≤(109/2:ℝ)-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=17) (by norm_num) ht0
    (ln:=(824621/200000:ℝ)) (un:=(2061553/500000:ℝ)) (lp:=(53033/12500:ℝ)) (up:=(4242641/1000000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 17 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=17) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 17 (824621/200000:ℝ) (2061553/500000:ℝ) (53033/12500:ℝ) (4242641/1000000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 17 (824621/200000:ℝ) (2061553/500000:ℝ) (53033/12500:ℝ) (4242641/1000000:ℝ) t)^2 =
        (1400128392530854290861265276211028779880239/9144285766373516172109115693765625000000:ℝ)*(t-51)^0*((109/2:ℝ)-t)^6 + (12959849178108300014259835538118462152382209/13716428649560274258163673540648437500000:ℝ)*(t-51)^1*((109/2:ℝ)-t)^5 + (199857959972703459417678559481624436157200881/82298571897361645548982041243890625000000:ℝ)*(t-51)^2*((109/2:ℝ)-t)^4 + (68465100920804395990124169068174770841078501/20574642974340411387245510310972656250000:ℝ)*(t-51)^3*((109/2:ℝ)-t)^3 + (211006802451709617132781964957608427008837001/82298571897361645548982041243890625000000:ℝ)*(t-51)^4*((109/2:ℝ)-t)^2 + (577837911784185496921007235303060253970681/548657145982410970326546941625937500000:ℝ)*(t-51)^5*((109/2:ℝ)-t)^1 + (2636314224107242570572392288308759500311/14630857226197625875374585110025000000:ℝ)*(t-51)^6*((109/2:ℝ)-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_18 {t : ℝ} (ht : t∈Set.Icc (109/2:ℝ) 58) :
    (adaptiveOuterBoundAt 18 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-(109/2:ℝ) := by linarith only [ht.1]
  have hright : 0≤58-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=18) (by norm_num) ht0
    (ln:=(53033/12500:ℝ)) (un:=(4242641/1000000:ℝ)) (lp:=(2179449/500000:ℝ)) (up:=(4358899/1000000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 18 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=18) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 18 (53033/12500:ℝ) (4242641/1000000:ℝ) (2179449/500000:ℝ) (4358899/1000000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 18 (53033/12500:ℝ) (4242641/1000000:ℝ) (2179449/500000:ℝ) (4358899/1000000:ℝ) t)^2 =
        (39705814552440382008146276695372051752671/221022551227671339473812691390625000000:ℝ)*(t-(109/2:ℝ))^0*(58-t)^6 + (183454416064351723504648987871052995557643/165766913420753504605359518542968750000:ℝ)*(t-(109/2:ℝ))^1*(58-t)^5 + (2824474390745471037036324256998859583661037/994601480524521027632157111257812500000:ℝ)*(t-(109/2:ℝ))^2*(58-t)^4 + (1932055620165211876694103844579493699775479/497300740262260513816078555628906250000:ℝ)*(t-(109/2:ℝ))^3*(58-t)^3 + (5945213584385881774828581826276434842429879/1989202961049042055264314222515625000000:ℝ)*(t-(109/2:ℝ))^4*(58-t)^2 + (20320031417102464606004372580613400150233/16576691342075350460535951854296875000:ℝ)*(t-(109/2:ℝ))^5*(58-t)^1 + (115712373773290930734754720688909906471/552556378069178348684531728476562500:ℝ)*(t-(109/2:ℝ))^6*(58-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_19 {t : ℝ} (ht : t∈Set.Icc 58 (123/2:ℝ)) :
    (adaptiveOuterBoundAt 19 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-58 := by linarith only [ht.1]
  have hright : 0≤(123/2:ℝ)-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=19) (by norm_num) ht0
    (ln:=(2179449/500000:ℝ)) (un:=(4358899/1000000:ℝ)) (lp:=(894427/200000:ℝ)) (up:=(559017/125000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 19 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=19) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 19 (2179449/500000:ℝ) (4358899/1000000:ℝ) (894427/200000:ℝ) (559017/125000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 19 (2179449/500000:ℝ) (4358899/1000000:ℝ) (894427/200000:ℝ) (559017/125000:ℝ) t)^2 =
        (189592510051573311991800231788057525616412631/907823021633211850701331743268205625000000:ℝ)*(t-58)^0*((123/2:ℝ)-t)^6 + (4373427364730992407830315277465816913726607749/3404336331124544440129994037255771093750000:ℝ)*(t-58)^1*((123/2:ℝ)-t)^5 + (336179799774185702938625796168936050462274947557/102130089933736333203899821117673132812500000:ℝ)*(t-58)^2*((123/2:ℝ)-t)^4 + (229634719096954754913478369429810882805897942639/51065044966868166601949910558836566406250000:ℝ)*(t-58)^3*((123/2:ℝ)-t)^3 + (705640128470793166490203022642462849341547960759/204260179867472666407799642235346265625000000:ℝ)*(t-58)^4*((123/2:ℝ)-t)^2 + (6021326988159569739158664595957106128639477447/4255420413905680550162492546569713867187500:ℝ)*(t-58)^5*((123/2:ℝ)-t)^1 + (85607935469889066046644141148304247729327179/354618367825473379180207712214142822265625:ℝ)*(t-58)^6*((123/2:ℝ)-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_20 {t : ℝ} (ht : t∈Set.Icc (123/2:ℝ) 65) :
    (adaptiveOuterBoundAt 20 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-(123/2:ℝ) := by linarith only [ht.1]
  have hright : 0≤65-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=20) (by norm_num) ht0
    (ln:=(894427/200000:ℝ)) (un:=(559017/125000:ℝ)) (lp:=(183303/40000:ℝ)) (up:=(286411/62500:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 20 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=20) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 20 (894427/200000:ℝ) (559017/125000:ℝ) (183303/40000:ℝ) (286411/62500:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 20 (894427/200000:ℝ) (559017/125000:ℝ) (183303/40000:ℝ) (286411/62500:ℝ) t)^2 =
        (185924763037395280322262209227323223856/772070998584959168893999631103515625:ℝ)*(t-(123/2:ℝ))^0*(65-t)^6 + (1142178391439207297142076518717934437272/772070998584959168893999631103515625:ℝ)*(t-(123/2:ℝ))^1*(65-t)^5 + (974271375258362731761286280371516756033/257356999528319722964666543701171875:ℝ)*(t-(123/2:ℝ))^2*(65-t)^4 + (3987931552639673278823791290093797739296/772070998584959168893999631103515625:ℝ)*(t-(123/2:ℝ))^3*(65-t)^3 + (3059820200603287079374774443901243874174/772070998584959168893999631103515625:ℝ)*(t-(123/2:ℝ))^4*(65-t)^2 + (46361438304642416611181975868187509616/28595222169813302551629615966796875:ℝ)*(t-(123/2:ℝ))^5*(65-t)^1 + (292605882840313092824428622419825199/1059082302585677872282578369140625:ℝ)*(t-(123/2:ℝ))^6*(65-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_21 {t : ℝ} (ht : t∈Set.Icc 65 (137/2:ℝ)) :
    (adaptiveOuterBoundAt 21 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-65 := by linarith only [ht.1]
  have hright : 0≤(137/2:ℝ)-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=21) (by norm_num) ht0
    (ln:=(183303/40000:ℝ)) (un:=(286411/62500:ℝ)) (lp:=(938083/200000:ℝ)) (up:=(293151/62500:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 21 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=21) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 21 (183303/40000:ℝ) (286411/62500:ℝ) (938083/200000:ℝ) (293151/62500:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 21 (183303/40000:ℝ) (286411/62500:ℝ) (938083/200000:ℝ) (293151/62500:ℝ) t)^2 =
        (11471587626989782354281900165791013873584/41614631114156596709311789795166015625:ℝ)*(t-65)^0*((137/2:ℝ)-t)^6 + (380102409352783147254526916002990136286832/224719008016445622230283664893896484375:ℝ)*(t-65)^1*((137/2:ℝ)-t)^5 + (131159057357352082500709412817984390643190324/30337066082220159001088294760676025390625:ℝ)*(t-65)^2*((137/2:ℝ)-t)^4 + (178752270410739843533230163744910715901455316/30337066082220159001088294760676025390625:ℝ)*(t-65)^3*((137/2:ℝ)-t)^3 + (136998827272343395716044314675296947374806164/30337066082220159001088294760676025390625:ℝ)*(t-65)^4*((137/2:ℝ)-t)^2 + (85212586791390676925692068393285178550156/46175138633516223745948698265869140625:ℝ)*(t-65)^5*((137/2:ℝ)-t)^1 + (22078339519905654682234164643387357496/70281793962733978304335918212890625:ℝ)*(t-65)^6*((137/2:ℝ)-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_22 {t : ℝ} (ht : t∈Set.Icc (137/2:ℝ) 72) :
    (adaptiveOuterBoundAt 22 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-(137/2:ℝ) := by linarith only [ht.1]
  have hright : 0≤72-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=22) (by norm_num) ht0
    (ln:=(938083/200000:ℝ)) (un:=(293151/62500:ℝ)) (lp:=(4795831/1000000:ℝ)) (up:=(599479/125000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 22 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=22) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 22 (938083/200000:ℝ) (293151/62500:ℝ) (4795831/1000000:ℝ) (599479/125000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 22 (938083/200000:ℝ) (293151/62500:ℝ) (4795831/1000000:ℝ) (599479/125000:ℝ) t)^2 =
        (22052473419300658543184010181372788270811779/70343493830551600939074158835117431640625:ℝ)*(t-(137/2:ℝ))^0*(72-t)^6 + (1216522891739857488233369319589638024216423482/633091444474964408451667429516056884765625:ℝ)*(t-(137/2:ℝ))^1*(72-t)^5 + (27955839143204358519554197305017157395280850421/5697823000274679676065006865644511962890625:ℝ)*(t-(137/2:ℝ))^2*(72-t)^4 + (38061025379752431128464994869393604520086932784/5697823000274679676065006865644511962890625:ℝ)*(t-(137/2:ℝ))^3*(72-t)^3 + (29141331599051917229338431960320601003392497721/5697823000274679676065006865644511962890625:ℝ)*(t-(137/2:ℝ))^4*(72-t)^2 + (1321879486811113930761739691137359115280340742/633091444474964408451667429516056884765625:ℝ)*(t-(137/2:ℝ))^5*(72-t)^1 + (24978095010370103660513832227821271166033439/70343493830551600939074158835117431640625:ℝ)*(t-(137/2:ℝ))^6*(72-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_23 {t : ℝ} (ht : t∈Set.Icc 72 (151/2:ℝ)) :
    (adaptiveOuterBoundAt 23 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-72 := by linarith only [ht.1]
  have hright : 0≤(151/2:ℝ)-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=23) (by norm_num) ht0
    (ln:=(4795831/1000000:ℝ)) (un:=(599479/125000:ℝ)) (lp:=(4898979/1000000:ℝ)) (up:=(244949/50000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 23 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=23) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 23 (4795831/1000000:ℝ) (599479/125000:ℝ) (4898979/1000000:ℝ) (244949/50000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 23 (4795831/1000000:ℝ) (599479/125000:ℝ) (4898979/1000000:ℝ) (244949/50000:ℝ) t)^2 =
        (11890606651064545026070107343539318426053164199/33549252816864445953558328650814180664062500:ℝ)*(t-72)^0*((151/2:ℝ)-t)^6 + (12135388033959184380074857159996850209617148853/5591542136144074325593054775135696777343750:ℝ)*(t-72)^1*((151/2:ℝ)-t)^5 + (20637648860536221373397531904692967231842448929/3727694757429382883728703183423797851562500:ℝ)*(t-72)^2*((151/2:ℝ)-t)^4 + (7017848550296208816555854367594682970500521229/931923689357345720932175795855949462890625:ℝ)*(t-72)^3*((151/2:ℝ)-t)^3 + (7157729772216516312708663999720324862714648843/1242564919143127627909567727807932617187500:ℝ)*(t-72)^4*((151/2:ℝ)-t)^2 + (486587166871091489007190493017625039423872999/207094153190521271318261287967988769531250:ℝ)*(t-72)^5*((151/2:ℝ)-t)^1 + (165356133250475058620510776379685491067387159/414188306381042542636522575935977539062500:ℝ)*(t-72)^6*((151/2:ℝ)-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_24 {t : ℝ} (ht : t∈Set.Icc (151/2:ℝ) 79) :
    (adaptiveOuterBoundAt 24 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-(151/2:ℝ) := by linarith only [ht.1]
  have hright : 0≤79-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=24) (by norm_num) ht0
    (ln:=(4898979/1000000:ℝ)) (un:=(244949/50000:ℝ)) (lp:=5) (up:=(5000001/1000000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 24 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=24) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 24 (4898979/1000000:ℝ) (244949/50000:ℝ) 5 (5000001/1000000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 24 (4898979/1000000:ℝ) (244949/50000:ℝ) 5 (5000001/1000000:ℝ) t)^2 =
        (1424231288570432018235908497750919/3573587666601769342640625000000:ℝ)*(t-(151/2:ℝ))^0*(79-t)^6 + (13070450091820800173778113304853691/5360381499902654013960937500000:ℝ)*(t-(151/2:ℝ))^1*(79-t)^5 + (39975526697875207734638958040762453/6432457799883184816753125000000:ℝ)*(t-(151/2:ℝ))^2*(79-t)^4 + (13582177195286662110623876012209651/1608114449970796204188281250000:ℝ)*(t-(151/2:ℝ))^3*(79-t)^3 + (41524107076372692581419531620910573/6432457799883184816753125000000:ℝ)*(t-(151/2:ℝ))^4*(79-t)^2 + (14102659809955889307343762670785771/5360381499902654013960937500000:ℝ)*(t-(151/2:ℝ))^5*(79-t)^1 + (1596216982315473806348544589989599/3573587666601769342640625000000:ℝ)*(t-(151/2:ℝ))^6*(79-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

private theorem adaptive_fixed_25 {t : ℝ} (ht : t∈Set.Icc 79 80) :
    (adaptiveOuterBoundAt 25 t)^2≤((27/10)*t+77)*(1+t^2) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have hleft : 0≤t-79 := by linarith only [ht.1]
  have hright : 0≤80-t := by linarith only [ht.2]
  have hQ := adaptiveRationalBound_sound (n:=25) (by norm_num) ht0
    (ln:=5) (un:=(5000001/1000000:ℝ)) (lp:=(5099019/1000000:ℝ)) (up:=(254951/50000:ℝ))
    (by norm_num) (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hM : 0≤adaptiveOuterBoundAt 25 t := (norm_nonneg _).trans
    (zetaPoleRemoved_disk_upper_at (N:=25) (by norm_num) t
      (Metric.mem_closedBall_self (by norm_num)))
  have hQsq : (adaptiveRationalBound 25 5 (5000001/1000000:ℝ) (5099019/1000000:ℝ) (254951/50000:ℝ) t)^2≤((27/10)*t+77)*(1+t^2) := by
    have he : ((27/10)*t+77)*(1+t^2)-(adaptiveRationalBound 25 5 (5000001/1000000:ℝ) (5099019/1000000:ℝ) (254951/50000:ℝ) t)^2 =
        (2368322250460805597603157923719/2888888306929000000000000:ℝ)*(t-79)^0*(80-t)^6 + (21429805958586658720425220085429/4333332460393500000000000:ℝ)*(t-79)^1*(80-t)^5 + (2908575271923958005899182485638249/233999952861249000000000000:ℝ)*(t-79)^2*(80-t)^4 + (974721851221776898228785803695529/58499988215312250000000000:ℝ)*(t-79)^3*(80-t)^3 + (2939794259833188931459508729553929/233999952861249000000000000:ℝ)*(t-79)^4*(80-t)^2 + (39406146586118692609992180172537/7799998428708300000000000:ℝ)*(t-79)^5*(80-t)^1 + (880345289732575685068500593591/1039999790494440000000000:ℝ)*(t-79)^6*(80-t)^0 := by
      norm_num [adaptiveRationalBound]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  exact (pow_le_pow_left₀ hM hQ 2).trans hQsq

theorem adaptiveOuterBound_square_finite {t : ℝ} (ht0 : 0≤t) (ht80 : t≤80) :
    (adaptiveOuterBound t)^2≤((27/10)*t+77)*(1+t^2) := by
  have h2 := adaptiveCutoff_ge_two t
  have hb := adaptiveCutoff_bounds t
  rw [abs_of_nonneg ht0] at hb
  unfold adaptiveOuterBound
  generalize he : adaptiveCutoff t=n at *
  have h26 : (n:ℝ)<26 := by linarith only [hb.2,ht80]
  have h25 : n≤25 := by
    have hlt : n<26 := by exact_mod_cast h26
    omega
  interval_cases n

  · apply adaptive_fixed_02
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_03
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_04
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_05
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_06
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_07
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_08
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_09
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_10
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_11
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_12
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_13
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_14
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_15
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_16
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_17
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_18
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_19
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_20
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_21
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_22
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_23
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_24
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

  · apply adaptive_fixed_25
    constructor <;> norm_num at * <;> linarith only [ht0,ht80,hb.1,hb.2]

-- END GENERATED ADAPTIVE CERTIFICATES

theorem adaptiveOuterBound_square (t : ℝ) :
    (adaptiveOuterBound t)^2≤((27/10)*|t|+77)*(1+t^2) := by
  have habs : adaptiveOuterBound |t|=adaptiveOuterBound t := by
    simp only [adaptiveOuterBound,adaptiveOuterBoundAt,adaptiveCutoff,abs_abs]
  by_cases ht : |t|≤80
  · have h := adaptiveOuterBound_square_finite (abs_nonneg t) ht
    simpa only [habs,sq_abs] using h
  · have h := adaptiveOuterBound_large (t:=|t|) (by linarith)
    rw [habs] at h
    have hs := pow_le_pow_left₀ (adaptiveOuterBound_nonneg t) h 2
    have hroot : Real.sqrt |t|^2=|t| := Real.sq_sqrt (abs_nonneg t)
    have he : ((1633/1000)*|t| *Real.sqrt |t|)^2=(2666689/1000000:ℝ)*|t|^3 := by
      rw [mul_pow,mul_pow,hroot]
      ring
    rw [he] at hs
    have hcube : 0≤|t|^3 := pow_nonneg (abs_nonneg t) 3
    have habssq : t^2=|t|^2 := (sq_abs t).symm
    rw [habssq]
    nlinarith only [hs,hcube,sq_nonneg |t|,abs_nonneg t]

theorem adaptiveOuterBound_le_sqrt (t : ℝ) :
    adaptiveOuterBound t≤Real.sqrt ((27/10)*|t|+77)*Real.sqrt (1+t^2) := by
  have h := adaptiveOuterBound_square t
  have hA := Real.sq_sqrt (show 0≤(27/10)*|t|+77 by positivity)
  have hB := Real.sq_sqrt (show 0≤1+t^2 by positivity)
  have hp : 0≤Real.sqrt ((27/10)*|t|+77)*Real.sqrt (1+t^2) := by positivity
  have he : (Real.sqrt ((27/10)*|t|+77)*Real.sqrt (1+t^2))^2=
      ((27/10)*|t|+77)*(1+t^2) := by rw [mul_pow,hA,hB]
  nlinarith only [h,he,hp]

theorem adaptiveEnvelope_arg_ge_two (t : ℝ) :
    (2:ℝ)≤(15/Real.pi^2)*Real.sqrt ((27/10)*|t|+77) := by
  have hpi0 : 0<Real.pi^2 := pow_pos Real.pi_pos 2
  have hpi : Real.pi^2≤16 := by nlinarith [Real.pi_pos,Real.pi_lt_four]
  have hk : (15/16:ℝ)≤15/Real.pi^2 := by
    apply (le_div_iff₀ hpi0).mpr
    linarith only [hpi]
  have hs : (8:ℝ)≤Real.sqrt ((27/10)*|t|+77) :=
    Real.le_sqrt_of_sq_le (by have := abs_nonneg t;nlinarith)
  have hm := mul_le_mul hk hs (by norm_num : (0:ℝ)≤8) (by positivity)
  linarith only [hm]

theorem adaptiveEnvelope_pos (t : ℝ) : 0<adaptiveEnvelope t := by
  apply Real.log_pos
  linarith only [adaptiveEnvelope_arg_ge_two t]

theorem adaptiveEnvelope_mono_abs {u t : ℝ} (h : |u|≤|t|) :
    adaptiveEnvelope u≤adaptiveEnvelope t := by
  apply Real.log_le_log (by positivity)
  gcongr

theorem adaptiveEnvelope_zero_le (t : ℝ) : adaptiveEnvelope 0≤adaptiveEnvelope t :=
  adaptiveEnvelope_mono_abs (by simp)

private theorem adaptiveEnvelope_growth {u t : ℝ}
    (h : (27/10)*|u|+77≤4*((27/10)*|t|+77)) :
    adaptiveEnvelope u≤2*adaptiveEnvelope t := by
  let A : ℝ := (15/Real.pi^2)*Real.sqrt ((27/10)*|t|+77)
  have hA : 2≤A := adaptiveEnvelope_arg_ge_two t
  have hs : Real.sqrt ((27/10)*|u|+77)≤2*Real.sqrt ((27/10)*|t|+77) := by
    have hr := Real.sq_sqrt (show 0≤(27/10)*|t|+77 by positivity)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [hr,h]
  have hm := mul_le_mul_of_nonneg_left hs (show 0≤15/Real.pi^2 by positivity)
  have hu0 : 0<(15/Real.pi^2)*Real.sqrt ((27/10)*|u|+77) := by positivity
  have hl := Real.log_le_log hu0 hm
  have he : (15/Real.pi^2)*(2*Real.sqrt ((27/10)*|t|+77))=2*A := by dsimp [A];ring
  rw [he,Real.log_mul (by norm_num) (by linarith : A≠0)] at hl
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hA
  change Real.log ((15/Real.pi^2)*Real.sqrt ((27/10)*|u|+77))≤2*Real.log A
  linarith only [hl,hlog]

theorem adaptiveEnvelope_nearby {u t : ℝ} (h : |u-t|≤2) :
    adaptiveEnvelope u≤2*adaptiveEnvelope t := by
  apply adaptiveEnvelope_growth
  have ha : |u|≤|t|+2 := by
    have hh : |u - t + t| ≤ |u - t| + |t| := by
      simpa only [Real.norm_eq_abs] using (norm_add_le (u - t) t)
    rw [sub_add_cancel] at hh
    linarith
  nlinarith [abs_nonneg t]

theorem adaptiveEnvelope_double_le (t : ℝ) : adaptiveEnvelope (2*t)≤2*adaptiveEnvelope t := by
  apply adaptiveEnvelope_growth
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [abs_nonneg t]


/-- A rational budget stronger than the manuscript's displayed upper bound. -/
def bAdaptive : ℝ := 7/5

theorem bAdaptive_pos : 0<bAdaptive := by norm_num [bAdaptive]

theorem bAdaptive_upper : bAdaptive≤(1413864/10^6:ℝ) := by norm_num [bAdaptive]

private theorem log_six_le_nine_fifths : Real.log 6≤(9/5:ℝ) := by
  have h₂ := Real.sum_range_sub_log_div_le (x := (1 / 3 : ℝ)) (by norm_num) 5
  have h₃ := Real.sum_range_sub_log_div_le (x := (1 / 2 : ℝ)) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h₂ h₃
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith only [(abs_le.mp h₂).2, (abs_le.mp h₃).2]

theorem adaptiveEnvelope_exp_le {u : ℝ} (hu : 2≤u) :
    adaptiveEnvelope (Real.exp u)≤bAdaptive*u := by
  have he : (Real.exp 1)^2≤Real.exp u := by
    rw [←Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by simpa using hu)
  have h7 : (7:ℝ)≤Real.exp u := by nlinarith [Real.exp_one_gt_d9]
  have hexp : (Real.exp (u/2))^2=Real.exp u := by
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  have hroot : Real.sqrt ((27/10)*Real.exp u+77)≤(15/4)*Real.exp (u/2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [hexp,h7]
  have hpi0 : 0<Real.pi^2 := pow_pos Real.pi_pos 2
  have hpi : 15/Real.pi^2≤(25/16:ℝ) := by
    apply (div_le_iff₀ hpi0).mpr
    nlinarith [Real.pi_gt_d2]
  have harg : (15/Real.pi^2)*Real.sqrt ((27/10)*Real.exp u+77)≤6*Real.exp (u/2) := by
    have hm := mul_le_mul hpi hroot (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤25/16)
    have hp := Real.exp_pos (u/2)
    linarith only [hm,hp]
  have hl := Real.log_le_log (by positivity : 0<(15/Real.pi^2)*
      Real.sqrt ((27/10)*Real.exp u+77)) harg
  rw [Real.log_mul (by norm_num) (Real.exp_pos (u/2)).ne',Real.log_exp] at hl
  unfold adaptiveEnvelope bAdaptive
  rw [abs_of_pos (Real.exp_pos u)]
  linarith only [hl,log_six_le_nine_fifths,hu]

theorem adaptiveOuterBound_le_center_mul_exp (t : ℝ) :
    adaptiveOuterBound t≤(Real.pi^2/15)*Real.sqrt (1+t^2)*Real.exp (adaptiveEnvelope t) := by
  have he : Real.exp (adaptiveEnvelope t)=
      (15/Real.pi^2)*Real.sqrt ((27/10)*|t|+77) := by
    apply Real.exp_log
    positivity
  rw [he]
  convert adaptiveOuterBound_le_sqrt t using 1
  field_simp [Real.pi_ne_zero] <;> ring


end
end JacobsthalFormal.V6Transfer
