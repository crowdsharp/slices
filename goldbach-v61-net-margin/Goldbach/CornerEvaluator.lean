import Goldbach.CornerSupport

/-! Soundness of the source's rounded upper corner: exponential ceiling,
upper exponent, individual logarithmic factors and the ordered finite sum.
The executable domain/positivity checks remain explicit hypotheses. -/
open scoped BigOperators
namespace Goldbach
namespace RankinSeries
namespace Corner
open FixedPoint Logarithm Evaluation PrimeTable

def ExpBounds (I : Interval) : Prop := |I.lo| ≤ 10^31 ∧ |I.hi| ≤ 10^31
instance (I : Interval) : Decidable (ExpBounds I) := inferInstanceAs (Decidable (_ ∧ _))

def expValue (I : Interval) : Interval := Exponential.intervalEval (10^15) (10^9) logTwo I

theorem expValue_sound {I : Interval} {x : ℝ} (hx : Contains (10^15) I x) (h : ExpBounds I) :
    Contains (10^15) (expValue I) (Real.exp x) :=
  Exponential.revision4_exp_certified hx h.1 h.2

def cutoffUnits (U : Interval) : ℤ := ceilDiv (expValue (point U.hi)).hi (10^15)

theorem cutoffUnits_bound {U : Interval} {q : ℝ} (hq : 0 < q)
    (hlog : Real.log q ≤ (U.hi : ℝ)/(10^15 : ℝ)) (hb : ExpBounds (point U.hi)) :
    q ≤ (cutoffUnits U : ℝ) := by
  have hs : (0 : ℤ) < 10^15 := by norm_num
  have he := (contains_bounds hs (expValue_sound (point_sound hs U.hi) hb)).2
  have hc := le_ceilDiv (expValue (point U.hi)).hi hs
  have hqexp : q ≤ Real.exp ((U.hi : ℝ)/(10^15 : ℝ)) := by
    simpa only [Real.exp_log hq] using Real.exp_le_exp.mpr hlog
  simp only [Int.cast_pow,Int.cast_ofNat] at he hc
  exact hqexp.trans (he.trans hc)

def exponentUnits (A L : Interval) : ℤ := (divCode (10^15) A (point L.lo)).hi
noncomputable def sigma (A L : Interval) : ℝ := (exponentUnits A L : ℝ)/(10^15 : ℝ)

theorem exponentUnits_upper {A L : Interval} {α : ℝ}
    (hA : Contains (10^15) A α) (hlo : 0 < L.lo) :
    α/((L.lo : ℝ)/(10^15 : ℝ)) ≤ sigma A L := by
  have hs : (0 : ℤ) < 10^15 := by norm_num
  have h := (contains_bounds hs
    (divCode_sound (J := point L.lo) hs (Or.inl hlo) hA (point_sound hs L.lo))).2
  simpa only [sigma,exponentUnits,Int.cast_pow,Int.cast_ofNat] using h

theorem sigma_nonneg {A L : Interval} {α : ℝ}
    (hA : Contains (10^15) A α) (hα : 0 ≤ α) (hlo : 0 < L.lo) : 0 ≤ sigma A L := by
  have hl : (0 : ℝ) < (L.lo : ℝ)/(10^15 : ℝ) := by
    apply div_pos (by exact_mod_cast hlo) (by norm_num)
  exact (div_nonneg hα hl.le).trans (exponentUnits_upper hA hlo)

theorem sigma_bound {A L : Interval} {α q : ℝ}
    (hA : Contains (10^15) A α) (hα : 0 ≤ α) (hlo : 0 < L.lo)
    (hlog : (L.lo : ℝ)/(10^15 : ℝ) ≤ Real.log q) : α/Real.log q ≤ sigma A L := by
  have hl : (0 : ℝ) < (L.lo : ℝ)/(10^15 : ℝ) := by
    apply div_pos (by exact_mod_cast hlo) (by norm_num)
  exact (div_le_div_of_nonneg_left hα hl hlog).trans (exponentUnits_upper hA hlo)

def powerInput (p : ℕ) (s : ℤ) : Interval := mulCode (10^15) (lnInteger p) (point s)

def factorFromExp (p : ℕ) (E : Interval) : Interval :=
  add (exact (10^15) 1)
    (divCode (10^15)
      (mulCode (10^15) (exact (10^15) 2)
        (sub E (exact (10^15) 1)))
      (exact (10^15) (p : ℤ)))

def factorInterval (p : ℕ) (s : ℤ) : Interval := factorFromExp p (expValue (powerInput p s))

def logTermInterval (p : ℕ) (s : ℤ) : Interval := lnInterval (factorInterval p s)

theorem powerInput_sound {p : ℕ} (hp : 0 < p) (s : ℤ) :
    Contains (10^15) (powerInput p s) (Real.log (p : ℝ)*((s : ℝ)/(10^15 : ℝ))) := by
  have hs : (0 : ℤ) < 10^15 := by norm_num
  simpa only [powerInput,Int.cast_pow,Int.cast_ofNat] using
    mulCode_sound hs (lnInteger_sound hp) (point_sound hs s)

theorem factorInterval_sound {p : ℕ} (hp : 0 < p) {s : ℤ} (hb : ExpBounds (powerInput p s)) :
    Contains (10^15) (factorInterval p s) (LogDP.rankinFactor p ((s : ℝ)/(10^15 : ℝ))) := by
  have hscale : (0 : ℤ) < 10^15 := by norm_num
  have he := expValue_sound (powerInput_sound hp s) hb
  have hd : 0 < (exact (10^15) (p : ℤ)).lo := by
    change 0 < (10^15 : ℤ)*(p : ℤ)
    exact mul_pos hscale (by exact_mod_cast hp)
  have ht := add_sound (exact_sound (10^15) 1)
    (divCode_sound hscale (Or.inl hd)
      (mulCode_sound hscale (exact_sound (10^15) 2)
        (sub_sound he (exact_sound (10^15) 1))) (exact_sound (10^15) (p : ℤ)))
  simpa only [factorInterval,factorFromExp,LogDP.rankinFactor,Real.rpow_def_of_pos (by exact_mod_cast hp : (0 : ℝ) < p),
    Int.cast_one,Int.cast_ofNat,Int.cast_natCast] using ht

theorem expValue_lo_nonneg (I : Interval) : 0 ≤ (expValue I).lo := le_max_left _ _

theorem factorFromExp_lo_pos {p : ℕ} (hp : 5 ≤ p) {E : Interval}
    (hlo : 0 ≤ E.lo) (hhi : 0 ≤ E.hi) : 0 < (factorFromExp p E).lo := by
  have hs : (0 : ℤ) < 10^15 := by norm_num
  have hpZ : (5 : ℤ) ≤ p := by exact_mod_cast hp
  have hppos : (0 : ℤ) < p := by omega
  let M := mulCode (10^15) (exact (10^15) 2) (sub E (exact (10^15) 1))
  have hm : -2*(10^15 : ℤ) ≤ M.lo := by
    dsimp only [M,mulCode]
    split_ifs
    · apply (Int.le_ediv_iff_mul_le hs).mpr
      dsimp [exact,sub]
      nlinarith
    · change -2*(10^15 : ℤ) ≤ mulLower (exact (10^15) 2) (sub E (exact (10^15) 1))/(10^15)
      apply (Int.le_ediv_iff_mul_le hs).mpr
      simp only [mulLower,exact,sub,le_min_iff]
      constructor <;> constructor <;> nlinarith
  have hdiv : -(10^15 : ℤ)+1 ≤ M.lo/(p : ℤ) := by
    apply (Int.le_ediv_iff_mul_le hppos).mpr
    nlinarith
  unfold factorFromExp
  rw [divCode_exact_den hs hppos]
  change 0 < (10^15 : ℤ)*1+M.lo/(p : ℤ)
  omega

theorem factorInterval_lo_pos {p : ℕ} (hp : 5 ≤ p) {s : ℤ}
    (hb : ExpBounds (powerInput p s)) : 0 < (factorInterval p s).lo := by
  have he := expValue_sound (powerInput_sound (show 0 < p by omega) s) hb
  have hlo := expValue_lo_nonneg (powerInput p s)
  exact factorFromExp_lo_pos hp hlo (hlo.trans (contains_ordered he))

theorem logTermInterval_sound {p : ℕ} (hp : 5 ≤ p) {s : ℤ}
    (hb : ExpBounds (powerInput p s)) :
    Contains (10^15) (logTermInterval p s)
      (Real.log (LogDP.rankinFactor p ((s : ℝ)/(10^15 : ℝ)))) :=
  lnInterval_sound (factorInterval_lo_pos hp hb) (factorInterval_sound (by omega) hb)

def TermChecks (n s : ℤ) : Prop := ∀ p ∈ cornerPrimes n, ExpBounds (powerInput p s)
instance (n s : ℤ) : Decidable (TermChecks n s) :=
  inferInstanceAs (Decidable (∀ p ∈ cornerPrimes n, ExpBounds (powerInput p s)))

def sumUnits (n s : ℤ) : ℤ := ((cornerPrimes n).map (fun p => (logTermInterval p s).hi)).sum

theorem sumUnits_eq (n s : ℤ) :
    sumUnits n s = ∑ p ∈ (cornerPrimes n).toFinset, (logTermInterval p s).hi :=
  (List.sum_toFinset _ (cornerPrimes_nodup n)).symm

theorem sumUnits_bound {n s : ℤ} (hchecks : TermChecks n s) :
    LogDP.rankinLog (cornerPrimes n).toFinset ((s : ℝ)/(10^15 : ℝ)) ≤
      (sumUnits n s : ℝ)/(10^15 : ℝ) := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10^15)).mpr
  have ht : ∀ p ∈ (cornerPrimes n).toFinset,
      (10^15 : ℝ)*Real.log (LogDP.rankinFactor p ((s : ℝ)/(10^15 : ℝ))) ≤
        ((logTermInterval p s).hi : ℝ) := by
    intro p hp
    have hm := List.mem_toFinset.mp hp
    simpa only [Int.cast_pow,Int.cast_ofNat] using
      (logTermInterval_sound (mem_cornerPrimes.mp hm).2.1 (hchecks p hm)).2
  have hh := Finset.sum_le_sum ht
  rw [sumUnits_eq]
  push_cast
  simpa only [LogDP.rankinLog,Finset.mul_sum,mul_comm] using hh

theorem corner_bound {P : Finset ℕ} {A L U : Interval} {α q : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) (hPq : ∀ p ∈ P, (p : ℝ) < q)
    (hq : 0 < q) (hq20 : q ≤ 20000) (hA : Contains (10^15) A α) (hα : 0 ≤ α)
    (hlo : 0 < L.lo) (hl : (L.lo : ℝ)/(10^15 : ℝ) ≤ Real.log q)
    (hu : Real.log q ≤ (U.hi : ℝ)/(10^15 : ℝ)) (hU : ExpBounds (point U.hi))
    (hterms : TermChecks (cutoffUnits U) (exponentUnits A L)) :
    LogDP.rankinLog P (α/Real.log q) ≤
      (sumUnits (cutoffUnits U) (exponentUnits A L) : ℝ)/(10^15 : ℝ) := by
  have hsub := subset_cornerPrimes hprime h5 hPq hq20 (cutoffUnits_bound hq hu hU)
  have hP3 : ∀ p ∈ P, 3 ≤ p := fun p hp => le_trans (by omega) (h5 p hp)
  have hC3 : ∀ p ∈ (cornerPrimes (cutoffUnits U)).toFinset, 3 ≤ p := by
    intro p hp
    have hm := (mem_cornerPrimes.mp (List.mem_toFinset.mp hp)).2.1
    omega
  exact (LogDP.rankinLog_mono_exponent hP3 (sigma_bound hA hα hlo hl)).trans
    ((LogDP.rankinLog_mono_set hsub hC3 (sigma_nonneg hA hα hlo)).trans (sumUnits_bound hterms))

end Corner
end RankinSeries
end Goldbach
