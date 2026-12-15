import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Kourbatov–Firoozbakht Sufficient Ratio max_{31≤p<q≤1000} (q − p) / ((log p)² − log p) ≤ C (`max_{31 <= p < q <= 1000 consec primes} (q - p) / ((log p)^2 - log p) <= C  (0.794515... at 113 -> 127 < 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p q : ℕ, 31 ≤ p ∧ p < q ∧ q ≤ 1000 ∧ Nat.Prime p ∧ Nat.Prime q ∧ (∀ m : ℕ, p < m ∧ m < q → ¬ Nat.Prime m) → ((q : ℝ) - (p : ℝ)) ≤ C * ((Real.log (p : ℝ)) ^ 2 - Real.log (p : ℝ))

private def trial (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (n%(k+2) ≠ 0) && trial n k

private theorem trial_correct (n k : ℕ) :
    trial n k = true ↔ ∀ d, 2 ≤ d → d ≤ k+1 → ¬d ∣ n := by
  induction k with
  | zero => simp only [trial,true_iff]; intro d hd hdp; omega
  | succ k ih =>
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq,ih,Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨ht,h⟩ d hmin hmax
      by_cases he : d=k+2
      · simpa only [he] using ht
      · exact h d hmin (by omega)
    · intro h
      exact ⟨h (k+2) (by omega) (by omega),fun d hd hdp => h d hd (by omega)⟩

private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n (n.sqrt-1)

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,trial_correct]
  exact and_congr_right fun _ => ⟨fun h d hd hb => h d hd (by omega),
    fun h d hd hb => h d hd (by omega)⟩

private def nextPrime (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if primeTest (p+1) then p+1 else nextPrime (p+1) k

private theorem nextPrime_spec (p k : ℕ) (h : nextPrime p k ≠ 0) :
    p < nextPrime p k ∧ (nextPrime p k).Prime := by
  induction k generalizing p with
  | zero => exact (h rfl).elim
  | succ k ih =>
    rw [nextPrime] at h ⊢
    by_cases hp : primeTest (p+1) = true
    · simpa only [ite_eq_left hp] using And.intro (Nat.lt_succ_self p) ((prime_correct _).1 hp)
    · rw [ite_eq_right hp] at h ⊢
      obtain ⟨h₁,h₂⟩ := ih _ h
      exact ⟨(Nat.lt_succ_self p).trans h₁, h₂⟩

private theorem nextPrime_eq (p q : ℕ) (h : nextPrime p 64 ≠ 0)
    (hmin : ∀ m, p < m → m < q → ¬m.Prime) :
    q ≤ nextPrime p 64 := by
  obtain ⟨h₁,h₂⟩ := nextPrime_spec p 64 h
  exact le_of_not_gt (fun hlt => hmin _ h₁ hlt h₂)

private def scanOK (check : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (!primeTest (lo+k) || check (lo+k)) && scanOK check lo k

private theorem scan_spec (check : ℕ → Bool) (lo k p : ℕ) (hl : lo ≤ p) (hu : p < lo+k)
    (hp : p.Prime) (h : scanOK check lo k = true) : check p = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [scanOK, Bool.and_eq_true] at h
    by_cases he : p = lo+k
    · subst p
      simpa only [(prime_correct _).2 hp, Bool.not_true, Bool.false_or] using h.1
    · exact ih (by omega) h.2

private def logNum (p : ℕ) : ℕ :=
  let t := 2^p.log2
  p.log2*693147*(p+t)+2000000*(p-t)

private def logDen (p : ℕ) : ℕ := 1000000*(p+2^p.log2)

private def testGap (p : ℕ) : Bool :=
  if p = 113 then true else
  let q := nextPrime p 64
  let L := logNum p
  let D := logDen p
  decide (q ≠ 0) && decide (2^p.log2 ≤ p) && decide (D ≤ L) &&
    decide (4*(q-p)*D^2 ≤ 3*(L^2-L*D))

section Verification
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
private theorem chunk0 : scanOK testGap 31 100 = true := by decide +kernel
private theorem chunk1 : scanOK testGap 131 100 = true := by decide +kernel
private theorem chunk2 : scanOK testGap 231 100 = true := by decide +kernel
private theorem chunk3 : scanOK testGap 331 100 = true := by decide +kernel
private theorem chunk4 : scanOK testGap 431 100 = true := by decide +kernel
private theorem chunk5 : scanOK testGap 531 100 = true := by decide +kernel
private theorem chunk6 : scanOK testGap 631 100 = true := by decide +kernel
private theorem chunk7 : scanOK testGap 731 100 = true := by decide +kernel
private theorem chunk8 : scanOK testGap 831 100 = true := by decide +kernel
private theorem chunk9 : scanOK testGap 931 69 = true := by decide +kernel
end Verification

private theorem gp p (hl : 31 ≤ p) (hu : p ≤ 999) (hp : p.Prime) : testGap p = true := by
  by_cases h : p < 131
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk0
  by_cases h : p < 231
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk1
  by_cases h : p < 331
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk2
  by_cases h : p < 431
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk3
  by_cases h : p < 531
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk4
  by_cases h : p < 631
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk5
  by_cases h : p < 731
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk6
  by_cases h : p < 831
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk7
  by_cases h : p < 931
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk8
  exact scan_spec _ _ _ p (by omega) (by omega) hp chunk9

private theorem log_lower (p : ℕ) (htp : 2^p.log2 ≤ p) :
    (logNum p : ℝ) / (logDen p : ℝ) ≤ Real.log (p : ℝ) := by
  let t : ℕ := 2^p.log2
  have ht : 0 < (t : ℝ) := by positivity
  have hp : 0 < (p : ℝ) := lt_of_lt_of_le ht (by exact_mod_cast htp)
  have hdiv : 0 ≤ ((p : ℝ) - (t : ℝ)) / (t : ℝ) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast htp)) ht.le
  have hlog := Real.le_log_one_add_of_nonneg hdiv
  have h1 : 1+((p : ℝ)-(t : ℝ))/(t : ℝ) = (p : ℝ)/(t : ℝ) := by
    field_simp
    ring
  have h2 : 2*(((p : ℝ)-(t : ℝ))/(t : ℝ))/(((p : ℝ)-(t : ℝ))/(t : ℝ)+2)
      = 2*((p : ℝ)-(t : ℝ))/((p : ℝ)+(t : ℝ)) := by
    have he : ((p : ℝ)-(t : ℝ))/(t : ℝ)+2 = ((p : ℝ)+(t : ℝ))/(t : ℝ) := by
      field_simp [ht.ne']
      ring
    rw [he]
    field_simp [ht.ne', (add_pos hp ht).ne']
  rw [h1,h2,Real.log_div hp.ne' ht.ne'] at hlog
  have h3 : ((p.log2 : ℕ) : ℝ) * (693147 / 1000000) ≤ Real.log (t : ℝ) := by
    dsimp [t]
    push_cast
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)
  have h4 : ((logNum p : ℕ) : ℝ)/(logDen p : ℝ) =
      ((p.log2 : ℕ) : ℝ)*(693147/1000000) + 2*((p : ℝ)-(t : ℝ))/((p : ℝ)+(t : ℝ)) := by
    change ((p.log2*693147*(p+t)+2000000*(p-t) : ℕ) : ℝ) / ((1000000*(p+t) : ℕ) : ℝ) = _
    have hpt : t ≤ p := htp
    push_cast [Nat.cast_sub hpt]
    field_simp [(add_pos hp ht).ne']
    <;> ring
  linarith only [hlog,h3,h4]

private def logPartial (x : ℚ) (n : ℕ) : ℚ :=
  2 * ∑ i ∈ Finset.range n, x^(2*i+1) / (2*i+1 : ℕ)

private def logRemainder (x : ℚ) (n : ℕ) : ℚ :=
  2 * x^(2*n+1) / (1-x^2)

private theorem log_bounds (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (logPartial x n : ℝ) ≤ Real.log ((1+x)/(1-x) : ℝ) ∧
      Real.log ((1+x)/(1-x) : ℝ) ≤ ((logPartial x n + logRemainder x n : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have h1 : (x : ℝ) < 1 := by exact_mod_cast hx1
  have hL := Real.sum_range_le_log_div h0 h1 n
  have hU := Real.log_div_le_sum_range_add h0 h1 n
  unfold logPartial logRemainder
  push_cast
  constructor
  · linarith only [hL]
  · rw [mul_div_assoc]
    linarith only [hU]

private theorem log113_bounds :
    (4727387818712340568582/1000000000000000000000 : ℝ) ≤ Real.log 113 ∧ Real.log 113 ≤ (4727387818712340568583/1000000000000000000000 : ℝ) := by
  obtain ⟨h2L,h2U⟩ := log_bounds (1/3) (by norm_num) (by norm_num) 26
  obtain ⟨hmL,hmU⟩ := log_bounds (49/177) (by norm_num) (by norm_num) 26
  rw [show ((1 + ((1/3 : ℚ) : ℝ)) / (1 - ((1/3 : ℚ) : ℝ))) = 2 by norm_num] at h2L h2U
  rw [show ((1 + ((49/177 : ℚ) : ℝ)) / (1 - ((49/177 : ℚ) : ℝ))) = 113/64 by norm_num] at hmL hmU
  have hl : (4727387818712340568582/1000000000000000000000 : ℚ) ≤ 6 * logPartial (1/3) 26 + logPartial (49/177) 26 := by
    decide +kernel
  have hu : 6 * (logPartial (1/3) 26 + logRemainder (1/3) 26) +
      (logPartial (49/177) 26 + logRemainder (49/177) 26) ≤ (4727387818712340568583/1000000000000000000000 : ℚ) := by
    decide +kernel
  have hl' := (Rat.cast_le (K := ℝ)).2 hl
  have hu' := (Rat.cast_le (K := ℝ)).2 hu
  push_cast at hl' hu'
  simp only [Rat.cast_add] at h2U hmU
  have hm : Real.log (113/64 : ℝ) = Real.log 113 - 6 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (64 : ℝ) = 2^6 by norm_num,
      Real.log_pow]
    norm_num
  rw [hm] at hmL hmU
  constructor <;> linarith only [h2L,h2U,hmL,hmU,hl',hu']

private theorem gapTerm_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a^2-a ≤ b^2-b := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b+a-1 by linarith)]


theorem target_bound : target_pred (794515222167984901/1000000000000000000) := by
  rintro p q ⟨hlo,hpq,hhi,hp,hq,hm⟩
  have hmin m h₁ h₂ := hm m ⟨h₁,h₂⟩
  by_cases hex : p = 113
  · subst p
    have hq127 : q ≤ 127 := by
      by_contra! h
      exact hm 127 ⟨by decide, h⟩ (by decide)
    have hqR : (q : ℝ) ≤ 127 := by exact_mod_cast hq127
    have hmono := gapTerm_mono (by norm_num : (1 : ℝ) ≤ 4727387818712340568582/1000000000000000000000) log113_bounds.1
    have hh := mul_le_mul_of_nonneg_left hmono
      (by norm_num : (0 : ℝ) ≤ 794515222167984901/1000000000000000000)
    have hc : (14 : ℝ) ≤ (794515222167984901/1000000000000000000) *
        ((4727387818712340568582/1000000000000000000000)^2 - 4727387818712340568582/1000000000000000000000) := by norm_num
    linarith only [hqR, hh, hc]
  have hw := gp p hlo (by omega) hp
  simp only [testGap,ite_eq_right hex,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨hnz,ht⟩,hDL⟩,hgap⟩ := hw
  let r := nextPrime p 64
  let L := logNum p
  let D := logDen p
  have hqr : q ≤ r := nextPrime_eq p q hnz hmin
  have hpr : p ≤ r := hpq.le.trans hqr
  have hd : (0 : ℝ) < (D : ℝ) := by dsimp [D,logDen]; positivity
  have hDL_R : (D : ℝ) ≤ (L : ℝ) := by exact_mod_cast hDL
  have hlR : 1 ≤ (L : ℝ)/D := (le_div_iff₀ hd).2 (by simpa using hDL_R)
  have hLL := log_lower p ht
  have hsub : L*D ≤ L^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left L hDL
  have hg : (((4*(r-p)*D^2 : ℕ) : ℝ)) ≤ ((3*(L^2-L*D) : ℕ) : ℝ) := by
    exact_mod_cast hgap
  push_cast [Nat.cast_sub hsub, Nat.cast_sub hpr] at hg
  have hg' : (r : ℝ)-(p : ℝ) ≤ (3/4 : ℝ)*(((L : ℝ)/D)^2-(L : ℝ)/D) := by
    have hh : (r : ℝ)-(p : ℝ) ≤ 3*((L : ℝ)^2-(L : ℝ)*(D : ℝ))/(4*(D : ℝ)^2) :=
      (le_div_iff₀ (show 0 < 4*(D : ℝ)^2 by positivity)).2 (by nlinarith only [hg])
    convert hh using 1 <;> field_simp [hd.ne'] <;> ring
  have hmono : ((L : ℝ)/D)^2-(L : ℝ)/D ≤ (Real.log (p : ℝ))^2-Real.log (p : ℝ) := by
    have h0 : 0 ≤ Real.log (p : ℝ)-(L : ℝ)/D := sub_nonneg.mpr hLL
    have h1 : 0 ≤ Real.log (p : ℝ)+(L : ℝ)/D-1 := by linarith only [hlR,hLL]
    nlinarith only [mul_nonneg h0 h1]
  have hqrR : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqr
  have hpos0 := gapTerm_mono (a := 1) le_rfl (hlR.trans hLL)
  have hpos : 0 ≤ (Real.log (p : ℝ))^2-Real.log (p : ℝ) := by
    simpa only [one_pow,sub_self] using hpos0
  have h0 := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 3/4)
  have h1 := mul_le_mul_of_nonneg_right
    (by norm_num : (3/4 : ℝ) ≤ 794515222167984901/1000000000000000000) hpos
  linarith only [hqrR,hg',h0,h1]


end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
