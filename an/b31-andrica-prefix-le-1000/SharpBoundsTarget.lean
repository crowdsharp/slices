/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/an/b31-andrica-prefix-le-1000/ (exclude .lake/) -/

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.PrimeCounting

namespace SharpBounds

/-- Certified Andrica peak `√p_{k+1} - √p_k ≤ C` for all prime indices `k` with `Nat.nth Nat.Prime k ≤ 1000` (`C ≈ 0.671 < 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ k : ℕ, Nat.nth Nat.Prime k ≤ 1000 →
    Real.sqrt (Nat.nth Nat.Prime (k + 1) : ℝ) - Real.sqrt (Nat.nth Nat.Prime k : ℝ) ≤ C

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



private theorem nth_gap (k : ℕ) :
    Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k+1) ∧
    ∀ m, Nat.nth Nat.Prime k < m → m < Nat.nth Nat.Prime (k+1) → ¬m.Prime := by
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨hm (Nat.lt_succ_self k), ?_⟩
  intro m hl hu hp
  obtain ⟨j, _, he⟩ := Nat.exists_lt_card_nth_eq hp
  rw [← he] at hl hu
  have h₁ := hm.lt_iff_lt.1 hl
  have h₂ := hm.lt_iff_lt.1 hu
  omega

private def testGap := sqrtGapOK 670874 1000000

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
private theorem chunk9 : scanOK testGap 902 99 = true := by decide +kernel
end Verification

private theorem gp p (hl : 2 ≤ p) (hu : p ≤ 1000) (hp : p.Prime) : testGap p = true := by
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

theorem target_bound : target_pred (670874/1000000) := by
  refine ⟨by norm_num, ?_⟩
  intro k hk
  have hp := Nat.prime_nth_prime k
  obtain ⟨hpq,hmin⟩ := nth_gap k
  exact sqrtGap_of_OK 670874 1000000 _ _ (by decide) hpq hmin (gp _ hp.two_le hk hp)

#print axioms target_bound

end SharpBounds
