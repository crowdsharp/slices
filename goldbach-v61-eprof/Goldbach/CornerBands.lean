import Goldbach.RankinPrimeTable

/-! Exact coverage by the source's thirty logarithmic bands. Interval
containment is propagated through the actual fixed-point interpolation. -/
namespace Goldbach
namespace RankinSeries
namespace Corner
open FixedPoint Logarithm Evaluation

noncomputable def bandPoint (a b : ℝ) (j : ℕ) : ℝ := a+(b-a)*(j : ℝ)/30

theorem bandPoint_zero (a b : ℝ) : bandPoint a b 0 = a := by simp [bandPoint]
theorem bandPoint_thirty (a b : ℝ) : bandPoint a b 30 = b := by norm_num [bandPoint]

theorem chain_cover (f : ℕ → ℝ) (n : ℕ) {x : ℝ} :
    0 < n → f 0 ≤ x → x ≤ f n → ∃ j < n, f j ≤ x ∧ x ≤ f (j+1) := by
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn h0 hx
    by_cases hn0 : n = 0
    · subst n
      exact ⟨0,by omega,h0,hx⟩
    by_cases hxn : x ≤ f n
    · obtain ⟨j,hj,hl,hu⟩ := ih (by omega) h0 hxn
      exact ⟨j,by omega,hl,hu⟩
    · exact ⟨n,by omega,(le_of_not_ge hxn),hx⟩

theorem band_cover {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ j < 30, bandPoint a b j ≤ x ∧ x ≤ bandPoint a b (j+1) := by
  apply chain_cover (bandPoint a b) 30 (by omega)
  · simpa only [bandPoint_zero] using ha
  · simpa only [bandPoint_thirty] using hb

def startInt (Q : Interval) : ℤ := max 293 (Q.lo/(10^15))
def startNat (Q : Interval) : ℕ := (startInt Q).toNat

theorem startInt_ge (Q : Interval) : 293 ≤ startInt Q := le_max_left _ _

theorem startNat_cast (Q : Interval) : (startNat Q : ℤ) = startInt Q :=
  Int.toNat_of_nonneg (by have h := startInt_ge Q; omega)

theorem startNat_ge (Q : Interval) : 293 ≤ startNat Q := by
  have h := startInt_ge Q
  rw [← startNat_cast Q] at h
  exact_mod_cast h

theorem startInt_le {Q : Interval} {q : ℝ} (hQ : Contains (10^15) Q q) (hq : 293 ≤ q) :
    (startInt Q : ℝ) ≤ q := by
  have hfloor := floorDiv_le Q.lo (by norm_num : (0 : ℤ) < 10^15)
  have hb := (contains_bounds (by norm_num : (0 : ℤ) < 10^15) hQ).1
  unfold startInt
  push_cast
  exact max_le hq (hfloor.trans hb)

theorem startNat_le {Q : Interval} {q : ℝ} (hQ : Contains (10^15) Q q) (hq : 293 ≤ q) :
    (startNat Q : ℝ) ≤ q := by
  have he : (startNat Q : ℝ) = (startInt Q : ℝ) := by exact_mod_cast startNat_cast Q
  rw [he]
  exact startInt_le hQ hq

def node (Q : Interval) (j : ℕ) : Interval :=
  add (lnInteger (startNat Q))
    (mulCode (10^15) (sub log20k (lnInteger (startNat Q)))
      (rational (10^15) (j : ℤ) 30))

theorem node_sound (Q : Interval) (j : ℕ) :
    Contains (10^15) (node Q j)
      (bandPoint (Real.log (startNat Q : ℝ)) (Real.log 20000) j) := by
  have hs : (0 : ℤ) < 10^15 := by norm_num
  have hl := lnInteger_sound (show 0 < startNat Q by have h := startNat_ge Q; omega)
  have h := add_sound hl (mulCode_sound hs (sub_sound log20k_sound hl)
    (rational_sound (10^15) (j : ℤ) (by norm_num : (0 : ℤ) < 30)))
  simpa only [node,bandPoint,Int.cast_natCast,Int.cast_ofNat,mul_div_assoc] using h

theorem nodes_cover {Q : Interval} {qmin q : ℝ}
    (hQ : Contains (10^15) Q qmin) (hmin : 293 ≤ qmin) (hqmin : qmin ≤ q)
    (hq20 : q ≤ 20000) :
    ∃ j < 30, ((node Q j).lo : ℝ)/(10^15 : ℝ) ≤ Real.log q ∧
      Real.log q ≤ ((node Q (j+1)).hi : ℝ)/(10^15 : ℝ) := by
  have hs0 : (0 : ℝ) < startNat Q := by exact_mod_cast
    (show 0 < startNat Q by have h := startNat_ge Q; omega)
  have hsq : (startNat Q : ℝ) ≤ q := (startNat_le hQ hmin).trans hqmin
  have hq0 : 0 < q := hs0.trans_le hsq
  obtain ⟨j,hj,hl,hu⟩ := band_cover (Real.log_le_log hs0 hsq) (Real.log_le_log hq0 hq20)
  have hlow := (contains_bounds (by norm_num : (0 : ℤ) < 10^15) (node_sound Q j)).1
  have hhigh := (contains_bounds (by norm_num : (0 : ℤ) < 10^15) (node_sound Q (j+1))).2
  simp only [Int.cast_pow,Int.cast_ofNat] at hlow hhigh
  exact ⟨j,hj,hlow.trans hl,hu.trans hhigh⟩

theorem below_cutoff_branch {Q : Interval} {qmin q : ℝ}
    (hQ : Contains (10^15) Q qmin) (hmin : 293 ≤ qmin) (hqmin : qmin ≤ q)
    (hq20 : q < 20000) : startInt Q < 20000 := by
  have h : (startInt Q : ℝ) < 20000 := ((startInt_le hQ hmin).trans hqmin).trans_lt hq20
  exact_mod_cast h

end Corner
end RankinSeries
end Goldbach
