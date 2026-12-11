/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ko/b39-kourbatov-firoozbakht-gap-ratio-p31-to-1000/ (exclude .lake/) -/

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
  let q := nextPrime p 64
  let L := logNum p
  let D := logDen p
  decide (q ≠ 0) && decide (2^p.log2 ≤ p) && decide (D ≤ L) &&
    decide (100*(q-p)*D^2 ≤ 81*(L^2-L*D))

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

theorem target_bound : target_pred (81/100) := by
  rintro p q ⟨hlo,hpq,hhi,hp,hq,hm⟩
  have hmin m h₁ h₂ := hm m ⟨h₁,h₂⟩
  have hw := gp p hlo (by omega) hp
  simp only [testGap,Bool.and_eq_true,decide_eq_true_eq] at hw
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
  have hg : (((100*(r-p)*D^2 : ℕ) : ℝ)) ≤ ((81*(L^2-L*D) : ℕ) : ℝ) := by
    exact_mod_cast hgap
  push_cast [Nat.cast_sub hsub, Nat.cast_sub hpr] at hg
  have hg' : (r : ℝ)-(p : ℝ) ≤ (81/100 : ℝ)*(((L : ℝ)/D)^2-(L : ℝ)/D) := by
    have hh : (r : ℝ)-(p : ℝ) ≤ 81*((L : ℝ)^2-(L : ℝ)*(D : ℝ))/(100*(D : ℝ)^2) :=
      (le_div_iff₀ (show 0 < 100*(D : ℝ)^2 by positivity)).2 (by nlinarith only [hg])
    convert hh using 1 <;> field_simp [hd.ne'] <;> ring
  have hmono : ((L : ℝ)/D)^2-(L : ℝ)/D ≤ (Real.log (p : ℝ))^2-Real.log (p : ℝ) := by
    have h0 : 0 ≤ Real.log (p : ℝ)-(L : ℝ)/D := sub_nonneg.mpr hLL
    have h1 : 0 ≤ Real.log (p : ℝ)+(L : ℝ)/D-1 := by linarith only [hlR,hLL]
    nlinarith only [mul_nonneg h0 h1]
  have hqrR : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqr
  linarith only [hqrR,hg',hmono]

#print axioms target_bound

end SharpBounds
