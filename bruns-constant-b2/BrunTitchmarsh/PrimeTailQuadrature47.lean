import BrunTitchmarsh.PrimeTailCellsEval47
import BrunTitchmarsh.WideLogSound47
import BrunTitchmarsh.PrimeTailBridge47

namespace BrunTitchmarsh
open JacobsthalFormal JacobsthalLean Filter Set MeasureTheory intervalIntegral
open scoped BigOperators Topology
set_option Elab.async false
set_option maxHeartbeats 0
noncomputable section

theorem primeTailKernel_integral47 {a b : ℝ} (ha : 1<a) (hab : a≤b) :
    (∫ t in a..b, weightedPrimeTailKernel t)=weightedPrimeTailFunction a-weightedPrimeTailFunction b := by
  have hi : IntervalIntegrable weightedPrimeTailKernel volume a b := (weightedPrimeTailKernel_continuousOn (b := b) ha).intervalIntegrable_of_Icc hab
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x => -weightedPrimeTailFunction x) (weightedPrimeTailKernel t) t := by
    rw [uIcc_of_le hab] at ht
    simpa using (weightedPrimeTailFunction_hasDeriv (ha.trans_le ht.1)).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  linarith

theorem primeTail_cell_upper47 {M a b L A B : ℝ} (hM : 55 ≤ M) (ha : M+50<a) (hab : a≤b)
    (hL0 : 0≤L) (hL : L≤Real.log (a-M))
    (hA : Real.log a≤A) (hB : B≤Real.log b) :
    (∫ t in a..b, weightedPrimeTailIntegrand M t) ≤
      (2*(b-M)/(L+121/50))*(A/(a*(a-1))-B/(b*(b-1))) := by
  have ha1 : 1<a := by linarith
  have ha0 : 0<a := by linarith
  have ham : 0<a-1 := by linarith
  have hb0 : 0<b := by linarith
  have hbm : 0<b-1 := by linarith
  have hy0 : 0<b-M := by linarith
  have hden0 : 0<L+121/50 := by linarith
  have hC0 : 0≤2*(b-M)/(L+121/50) := by positivity
  have hk : IntervalIntegrable weightedPrimeTailKernel volume a b := (weightedPrimeTailKernel_continuousOn (b := b) ha1).intervalIntegrable_of_Icc hab
  have hi := weightedPrimeTailIntegrand_intervalIntegrable_subinterval (by linarith : 1<M)
    (by linarith : M≤a) hab
  have hcomp := intervalIntegral.integral_mono_on hab hi (hk.const_mul (2*(b-M)/(L+121/50))) (fun t ht => by
    have hc := primeCountingLargeBT_verified47 M (t-M) (by linarith) (by linarith [ht.1])
    rw [show M+(t-M)=t by ring] at hc
    have hl := Real.log_le_log (show 0<a-M by linarith) (show a-M≤t-M by linarith [ht.1])
    have hc' : primeCountingReal t-primeCountingReal M ≤ 2*(b-M)/(L+121/50) :=
      hc.le.trans ((div_le_div_of_nonneg_left (by linarith [ht.1] : 0≤2*(t-M))
        (by linarith : 0<L+121/50) (by linarith)).trans
        (div_le_div_of_nonneg_right (by linarith [ht.2]) (by linarith)))
    exact mul_le_mul_of_nonneg_right hc' (weightedPrimeTailKernel_pos (ha1.trans_le ht.1)).le)
  rw [intervalIntegral.integral_const_mul,primeTailKernel_integral47 ha1 hab] at hcomp
  apply hcomp.trans
  apply mul_le_mul_of_nonneg_left _ hC0
  unfold weightedPrimeTailFunction
  exact sub_le_sub (div_le_div_of_nonneg_right hA (by positivity))
    (div_le_div_of_nonneg_right hB (by have hb1 := ha1.trans_le hab; positivity))

theorem tailCellValid47_sound {m : ℕ} (hm : 55≤m) {c : TailCell47} (hc : TailCellValid47 m c) :
    (∫ t in (c.a : ℝ)..c.b, weightedPrimeTailIntegrand m t) ≤ (c.cap : ℝ)/1000000000000000000 := by
  rcases hc with ⟨ha,hab,hla,hlb,hly,hq⟩
  have haR : (m : ℝ)+50<c.a := by exact_mod_cast ha
  have habR : (c.a : ℝ)≤c.b := by exact_mod_cast hab
  have hmR : (55 : ℝ)≤m := by exact_mod_cast hm
  have hla' := wideLogPosNat47_sound hla
  have hlb' := wideLogPosNat47_sound hlb
  have hly' := wideLogPosNat47_sound hly
  norm_num only [Encloses,ivScale] at hla' hlb' hly'
  rw [Nat.cast_sub (by omega : m≤c.a)] at hly'
  have h := primeTail_cell_upper47 hmR haR habR
    (L := (c.ly.lo : ℝ)/1000000000000000000)
    (A := (c.la.hi : ℝ)/1000000000000000000)
    (B := (c.lb.lo : ℝ)/1000000000000000000)
    (by positivity) (by linarith [hly'.1]) (by linarith [hla'.2]) (by linarith [hlb'.1])
  apply h.trans
  have hqr : (2*((c.b : ℝ)-m)/((c.ly.lo : ℝ)/1000000000000000000+121/50))*
      ((c.la.hi : ℝ)/(1000000000000000000*c.a*((c.a : ℝ)-1))-
        (c.lb.lo : ℝ)/(1000000000000000000*c.b*((c.b : ℝ)-1))) ≤
        (c.cap : ℝ)/1000000000000000000 := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hcast
    exact hcast
  simpa only [div_div, mul_assoc] using hqr

theorem tailCellsValid47_end {m a : ℕ} {cs : List TailCell47} (h : tailCellsValid47 m a cs) :
    a≤tailCellsEnd47 a cs := by
  induction cs generalizing a with
  | nil => exact le_rfl
  | cons c cs ih =>
    rcases h with ⟨rfl,hc,hs⟩
    exact hc.2.1.trans (ih hs)

theorem tailCellsValid47_sound {m a : ℕ} (hm : 55≤m) (hma : m≤a) {cs : List TailCell47}
    (h : tailCellsValid47 m a cs) :
    (∫ t in (a : ℝ)..tailCellsEnd47 a cs, weightedPrimeTailIntegrand m t) ≤
      (tailCellsCap47 cs : ℝ)/1000000000000000000 := by
  induction cs generalizing a with
  | nil => simp [tailCellsEnd47,tailCellsCap47]
  | cons c cs ih =>
    rcases h with ⟨rfl,hc,hs⟩
    have hab := hc.2.1
    have hmb : m≤c.b := hma.trans hab
    have hEnd := tailCellsValid47_end hs
    have hi := weightedPrimeTailIntegrand_intervalIntegrable_subinterval (M := (m : ℝ)) (a := (c.a : ℝ)) (b := (c.b : ℝ))
      (by exact_mod_cast (show 1<m by omega)) (by exact_mod_cast hma) (by exact_mod_cast hab)
    have hj := weightedPrimeTailIntegrand_intervalIntegrable_subinterval (M := (m : ℝ)) (a := (c.b : ℝ)) (b := (tailCellsEnd47 c.b cs : ℝ))
      (by exact_mod_cast (show 1<m by omega)) (by exact_mod_cast hmb) (by exact_mod_cast hEnd)
    rw [tailCellsEnd47,← intervalIntegral.integral_add_adjacent_intervals hi hj]
    have h1 := tailCellValid47_sound hm hc
    have h2 := ih hmb hs
    simp only [tailCellsCap47,List.map_cons,List.sum_cons,Nat.cast_add] at *
    linarith

/-- Finite quadrature plus the proved rational far tail. -/
theorem primeTail_quadrature_upper47 (m : ℕ) (hm : 55≤m) {T C N : ℝ}
    (hT : 2*(m : ℝ)≤T) (hnearT : (m : ℝ)+51≤T)
    (hnear : (∫ t in (m : ℝ)..(m : ℝ)+51, weightedPrimeTailIntegrand m t) ≤ N)
    (hcells : (∫ t in ((m : ℝ)+51)..T, weightedPrimeTailIntegrand m t) ≤ C) :
    weightedPrimeCorrectionTail m ≤ N+C+4/(T-1) := by
  have hmR : (55 : ℝ)≤m := by exact_mod_cast hm
  have hm1 : (1 : ℝ)<m := by linarith
  have hT1 : 1<T := by linarith
  have hlim := ((primeTailRationalPrimitive_tendsto (m : ℝ)).sub_const
    (primeTailRationalPrimitive m T)).const_mul 4
  have hlim' := hlim.const_add (N+C)
  have hupper : weightedPrimeCorrectionTail m ≤ N+C+4*(0-primeTailRationalPrimitive m T) := by
    apply le_of_tendsto_of_tendsto (weightedPrimeTail_integral_tendsto hm1) hlim'
    filter_upwards [eventually_ge_atTop T] with b hb
    have hni := weightedPrimeTailIntegrand_intervalIntegrable_subinterval hm1 le_rfl
      (show (m : ℝ)≤(m : ℝ)+51 by linarith)
    have hci := weightedPrimeTailIntegrand_intervalIntegrable_subinterval hm1
      (show (m : ℝ)≤(m : ℝ)+51 by linarith) hnearT
    have hti := weightedPrimeTailIntegrand_intervalIntegrable_subinterval hm1
      (show (m : ℝ)≤T by linarith) hb
    have hleft := intervalIntegral.integral_add_adjacent_intervals hni hci
    have hwhole := intervalIntegral.integral_add_adjacent_intervals (hni.trans hci) hti
    have hrat := primeTailRational_intervalIntegrable (M := (m : ℝ)) hT1 hb
    have hf := intervalIntegral.integral_mono_on hb hti (hrat.const_mul 4)
      (fun t ht => by simpa only [mul_div_assoc] using
        weightedPrimeTail_far_pointwise primeCountingLargeBT_verified47 hmR (hT.trans ht.1))
    rw [intervalIntegral.integral_const_mul,primeTailRational_integral hT1 hb] at hf
    linarith
  apply hupper.trans
  dsimp [primeTailRationalPrimitive]
  have hmpos : (0 : ℝ)<(m : ℝ)-1 := by linarith
  have htpos : (0 : ℝ)<T-1 := by linarith
  have hn : 0≤((m : ℝ)-1)/(2*(T-1)^2) := by positivity
  simp only [div_eq_mul_inv] at hn ⊢
  nlinarith

end
end BrunTitchmarsh
