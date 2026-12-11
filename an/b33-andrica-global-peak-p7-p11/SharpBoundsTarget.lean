/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/an/b33-andrica-global-peak-p7-p11/ (exclude .lake/) -/

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Global Maximum of Andrica's Difference √p_{n+1} − √p_n Over the First 1,000 Primes (p ≤ 7,919) (`max_{p < q <= 7919 consecutive primes} (sqrt(q) - sqrt(p)) <= C  (peak sqrt(11) - sqrt(7) = 0.670873... < 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (p q : ℕ), p.Prime → q.Prime → p < q → q ≤ 7919 → (∀ m : ℕ, p < m → m < q → ¬ m.Prime) → Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) ≤ C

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

-- Below 90², a composite number has a prime factor at most 89.
private def smallFactorial : ℕ := 16507955160908461081216919262453619309839666236496541854913520707833171034378509739399912570787600662729080382999756800000000000000000000

private theorem smallFactorial_value : (89 : ℕ).factorial = smallFactorial := by decide +kernel

private def primeTest (n : ℕ) : Bool :=
  if 89 < n ∧ n < 8100 then decide (n.Coprime smallFactorial)
  else decide (2 ≤ n) && trial n (n.sqrt-1)

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  by_cases hb : 89 < n ∧ n < 8100
  · rw [primeTest, ite_eq_left hb, decide_eq_true_eq, ← smallFactorial_value,
      Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro h
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      nlinarith only [hs, hb.2, Nat.mul_self_le_mul_self (show 90 ≤ n.minFac by omega)]
    · intro hp
      simpa only [hp.minFac_eq] using hb.1
  · rw [primeTest, ite_eq_right hb, Nat.prime_def_le_sqrt]
    simp only [Bool.and_eq_true, decide_eq_true_eq, trial_correct]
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

private def sqrtGapOK (a b p : ℕ) : Bool :=
  let q := nextPrime p 64
  decide (q ≠ 0) &&
    decide (((q-p)*b^2-a^2)^2 ≤ 4*p*a^2*b^2)

private theorem sqrtGap_of_OK (a b p q : ℕ) (hb : 0 < b)
    (hpq : p < q) (hmin : ∀ m, p < m → m < q → ¬m.Prime)
    (h : sqrtGapOK a b p = true) :
    Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) ≤ (a : ℝ) / b := by
  simp only [sqrtGapOK, Bool.and_eq_true, decide_eq_true_eq] at h
  let r := nextPrime p 64
  have hqr : q ≤ r := nextPrime_eq p q h.1 hmin
  have hpr : p ≤ r := hpq.le.trans hqr
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have haR : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
  have hc : 0 ≤ (a : ℝ) / b := div_nonneg haR hbR.le
  have hs := Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ))
  have ht := Real.sq_sqrt (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))
  have hmono : Real.sqrt (q : ℝ) ≤ Real.sqrt (r : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hqr)
  have hsq : (r : ℝ) ≤ (Real.sqrt (p : ℝ) + (a : ℝ) / b)^2 := by
    by_cases hd : a^2 ≤ (r-p)*b^2
    · have hh := h.2
      change (( (r-p)*b^2-a^2)^2 ≤ 4*p*a^2*b^2) at hh
      have hr : ((r-p : ℕ) : ℝ) = (r : ℝ) - (p : ℝ) := Nat.cast_sub hpr
      have hhR := (show ((((r-p)*b^2-a^2 : ℕ) : ℝ)^2) ≤
          4*(p : ℝ)*(a : ℝ)^2*(b : ℝ)^2 by exact_mod_cast hh)
      rw [Nat.cast_sub hd] at hhR
      push_cast at hhR
      rw [hr] at hhR
      have hroot : ((r : ℝ)-(p : ℝ))*(b : ℝ)^2-(a : ℝ)^2 ≤
          2*Real.sqrt (p : ℝ)*(a : ℝ)*(b : ℝ) := by
        by_contra! hn
        have hnon : 0 ≤ 2*Real.sqrt (p : ℝ)*(a : ℝ)*(b : ℝ) := by positivity
        have hm := mul_self_lt_mul_self hnon hn
        nlinarith only [hm, hhR, congrArg (fun x : ℝ => 4*x*(a : ℝ)^2*(b : ℝ)^2) hs]
      have hscaled : (r : ℝ)*(b : ℝ)^2 ≤
          (Real.sqrt (p : ℝ)*(b : ℝ)+(a : ℝ))^2 := by
        nlinarith only [hroot, congrArg (fun x : ℝ => x*(b : ℝ)^2) hs]
      calc
        (r : ℝ) ≤ (Real.sqrt (p : ℝ)*(b : ℝ)+(a : ℝ))^2 / (b : ℝ)^2 :=
          (le_div_iff₀ (sq_pos_of_pos hbR)).2 hscaled
        _ = (Real.sqrt (p : ℝ)+(a : ℝ)/b)^2 := by field_simp
    · have hdR : ((r-p : ℕ) : ℝ)*(b : ℝ)^2 < (a : ℝ)^2 := by exact_mod_cast lt_of_not_ge hd
      rw [Nat.cast_sub hpr] at hdR
      have hnon : 0 ≤ 2*Real.sqrt (p : ℝ)*(a : ℝ)*(b : ℝ) := by positivity
      have hscaled : (r : ℝ)*(b : ℝ)^2 ≤
          (Real.sqrt (p : ℝ)*(b : ℝ)+(a : ℝ))^2 := by
        nlinarith only [hdR,hnon, congrArg (fun x : ℝ => x*(b : ℝ)^2) hs]
      calc
        (r : ℝ) ≤ (Real.sqrt (p : ℝ)*(b : ℝ)+(a : ℝ))^2 / (b : ℝ)^2 :=
          (le_div_iff₀ (sq_pos_of_pos hbR)).2 hscaled
        _ = (Real.sqrt (p : ℝ)+(a : ℝ)/b)^2 := by field_simp
  have hle : Real.sqrt (r : ℝ) ≤ Real.sqrt (p : ℝ) + (a : ℝ)/b := by
    by_contra! hn
    have hm := mul_self_lt_mul_self (add_nonneg (Real.sqrt_nonneg _) hc) hn
    nlinarith only [hm, ht, hsq]
  linarith only [hle,hmono]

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

private def testGap := sqrtGapOK 670874 1000000

section Verification
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
private theorem chunk0 : scanOK testGap 2 250 = true := by decide +kernel
private theorem chunk1 : scanOK testGap 252 250 = true := by decide +kernel
private theorem chunk2 : scanOK testGap 502 250 = true := by decide +kernel
private theorem chunk3 : scanOK testGap 752 250 = true := by decide +kernel
private theorem chunk4 : scanOK testGap 1002 250 = true := by decide +kernel
private theorem chunk5 : scanOK testGap 1252 250 = true := by decide +kernel
private theorem chunk6 : scanOK testGap 1502 250 = true := by decide +kernel
private theorem chunk7 : scanOK testGap 1752 250 = true := by decide +kernel
private theorem chunk8 : scanOK testGap 2002 250 = true := by decide +kernel
private theorem chunk9 : scanOK testGap 2252 250 = true := by decide +kernel
private theorem chunk10 : scanOK testGap 2502 250 = true := by decide +kernel
private theorem chunk11 : scanOK testGap 2752 250 = true := by decide +kernel
private theorem chunk12 : scanOK testGap 3002 250 = true := by decide +kernel
private theorem chunk13 : scanOK testGap 3252 250 = true := by decide +kernel
private theorem chunk14 : scanOK testGap 3502 250 = true := by decide +kernel
private theorem chunk15 : scanOK testGap 3752 250 = true := by decide +kernel
private theorem chunk16 : scanOK testGap 4002 250 = true := by decide +kernel
private theorem chunk17 : scanOK testGap 4252 250 = true := by decide +kernel
private theorem chunk18 : scanOK testGap 4502 250 = true := by decide +kernel
private theorem chunk19 : scanOK testGap 4752 250 = true := by decide +kernel
private theorem chunk20 : scanOK testGap 5002 250 = true := by decide +kernel
private theorem chunk21 : scanOK testGap 5252 250 = true := by decide +kernel
private theorem chunk22 : scanOK testGap 5502 250 = true := by decide +kernel
private theorem chunk23 : scanOK testGap 5752 250 = true := by decide +kernel
private theorem chunk24 : scanOK testGap 6002 250 = true := by decide +kernel
private theorem chunk25 : scanOK testGap 6252 250 = true := by decide +kernel
private theorem chunk26 : scanOK testGap 6502 250 = true := by decide +kernel
private theorem chunk27 : scanOK testGap 6752 250 = true := by decide +kernel
private theorem chunk28 : scanOK testGap 7002 250 = true := by decide +kernel
private theorem chunk29 : scanOK testGap 7252 250 = true := by decide +kernel
private theorem chunk30 : scanOK testGap 7502 250 = true := by decide +kernel
private theorem chunk31 : scanOK testGap 7752 167 = true := by decide +kernel
end Verification

private theorem fullChunk (i : ℕ) (hi : i < 31) : scanOK testGap (2+i*250) 250 = true := by
  interval_cases i
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
  · exact chunk8
  · exact chunk9
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15
  · exact chunk16
  · exact chunk17
  · exact chunk18
  · exact chunk19
  · exact chunk20
  · exact chunk21
  · exact chunk22
  · exact chunk23
  · exact chunk24
  · exact chunk25
  · exact chunk26
  · exact chunk27
  · exact chunk28
  · exact chunk29
  · exact chunk30

private theorem gp p (hl : 2 ≤ p) (hu : p ≤ 7918) (hp : p.Prime) : testGap p = true := by
  by_cases last : p < 7752
  · let i := (p-2)/250
    have hi : i < 31 := by dsimp [i]; omega
    have lo : 2+i*250 ≤ p := by dsimp [i]; omega
    have hi' : p < 2+i*250+250 := by dsimp [i]; omega
    exact scan_spec _ _ _ p lo hi' hp (fullChunk i hi)
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk31

theorem target_bound : target_pred (670874/1000000) := by
  intro p q hp hq hpq hqB hmin
  exact sqrtGap_of_OK 670874 1000000 p q (by decide) hpq hmin
    (gp p hp.two_le (by omega) hp)

#print axioms target_bound

end SharpBounds
