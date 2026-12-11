/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vi/b46-visser-fourth-root-prime-gap-max-le-1000/ (exclude .lake/) -/

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Fourth-Root Prime-Gap Peak max_{2≤p<q≤1000 Consecutive Primes} (q^{1/4} − p^{1/4}) ≤ C (11^{1/4} − 7^{1/4}) (`max_{2 <= p < q <= 1000 consecutive primes} (q^(1/4) - p^(1/4)) <= C  (1/4 -> sharp 0.1945837...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p ∈ Finset.Icc 2 997, ∀ q ∈ Finset.Icc (p + 1) 1000, Nat.Prime p → Nat.Prime q → (∀ m ∈ Finset.Icc (p + 1) (q - 1), ¬ Nat.Prime m) → ((q : ℝ) ^ ((1 : ℝ) / 4)) - ((p : ℝ) ^ ((1 : ℝ) / 4)) ≤ C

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


private def lowerRoot (d t : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k+1, lo, hi =>
    let m := (lo+hi)/2
    if m^d ≤ t then lowerRoot d t k m hi else lowerRoot d t k lo m

private def rootGapOK (d a b p : ℕ) : Bool :=
  let q := nextPrime p 64
  let lo := lowerRoot d (p*b^d) 40 0 (32*b)
  decide (q ≠ 0) && decide (lo^d ≤ p*b^d) && decide (q*b^d ≤ (lo+a)^d)

private theorem rootGap_of_OK (d a b p q : ℕ) (hb : 0 < b) (hd : d ≠ 0)
    (rp rq : ℝ) (hp : 0 ≤ rp) (hq : 0 ≤ rq)
    (hpowp : rp^d = (p : ℝ)) (hpowq : rq^d = (q : ℝ))
    (hmin : ∀ m, p < m → m < q → ¬m.Prime) (h : rootGapOK d a b p = true) :
    rq - rp ≤ (a : ℝ)/b := by
  let r := nextPrime p 64
  let lo := lowerRoot d (p*b^d) 40 0 (32*b)
  change (decide (r ≠ 0) && decide (lo^d ≤ p*b^d) && decide (r*b^d ≤ (lo+a)^d)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have hqr : q ≤ r := nextPrime_eq p q h.1.1 hmin
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hpR : ((lo : ℝ)^d) ≤ (p : ℝ)*(b : ℝ)^d := by exact_mod_cast h.1.2
  have hqR : (q : ℝ)*(b : ℝ)^d ≤ ((lo : ℝ)+(a : ℝ))^d := by
    exact_mod_cast (Nat.mul_le_mul_right (b^d) hqr).trans h.2
  rw [← hpowp, ← mul_pow] at hpR
  rw [← hpowq, ← mul_pow] at hqR
  have lower : (lo : ℝ) ≤ rp * (b : ℝ) :=
    le_of_pow_le_pow_left₀ hd (mul_nonneg hp hbR.le) hpR
  have upper : rq * (b : ℝ) ≤ (lo : ℝ)+(a : ℝ) :=
    le_of_pow_le_pow_left₀ hd (by positivity) hqR
  apply (le_div_iff₀ hbR).2
  linarith only [lower,upper,sub_mul rq rp (b : ℝ)]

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

private def testGap := rootGapOK 4 19458400 100000000

section Verification
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
private theorem chunk0 : scanOK testGap 2 100 = true := by decide +kernel
private theorem chunk1 : scanOK testGap 102 100 = true := by decide +kernel
private theorem chunk2 : scanOK testGap 202 100 = true := by decide +kernel
private theorem chunk3 : scanOK testGap 302 100 = true := by decide +kernel
private theorem chunk4 : scanOK testGap 402 100 = true := by decide +kernel
private theorem chunk5 : scanOK testGap 502 100 = true := by decide +kernel
private theorem chunk6 : scanOK testGap 602 100 = true := by decide +kernel
private theorem chunk7 : scanOK testGap 702 100 = true := by decide +kernel
private theorem chunk8 : scanOK testGap 802 100 = true := by decide +kernel
private theorem chunk9 : scanOK testGap 902 96 = true := by decide +kernel
end Verification

private theorem gp p (hl : 2 ≤ p) (hu : p ≤ 997) (hp : p.Prime) : testGap p = true := by
  by_cases h : p < 102
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk0
  by_cases h : p < 202
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk1
  by_cases h : p < 302
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk2
  by_cases h : p < 402
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk3
  by_cases h : p < 502
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk4
  by_cases h : p < 602
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk5
  by_cases h : p < 702
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk6
  by_cases h : p < 802
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk7
  by_cases h : p < 902
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk8
  exact scan_spec _ _ _ p (by omega) (by omega) hp chunk9

theorem target_bound : target_pred (19458400/100000000) := by
  intro p hpR q hqR hp hq hm
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.1 hpR
  obtain ⟨hqlo,hqhi⟩ := Finset.mem_Icc.1 hqR
  have hmin m (h₁ : p<m) (h₂ : m<q) := hm m (Finset.mem_Icc.2 ⟨by omega,by omega⟩)
  have hpw (n : ℕ) : ((n : ℝ)^((1 : ℝ)/4))^(4 : ℕ) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  exact rootGap_of_OK 4 19458400 100000000 p q (by decide) (by decide)
    _ _ (Real.rpow_nonneg (Nat.cast_nonneg p) _) (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    (hpw p) (hpw q) hmin (gp p hlo hhi hp)

#print axioms target_bound

end SharpBounds
