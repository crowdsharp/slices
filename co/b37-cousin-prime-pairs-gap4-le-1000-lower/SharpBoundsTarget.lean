import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/- @donor: structural-prime-pattern-count | Certifies finite prime constellations with arbitrary offsets, interval endpoints, and trial division fuel. -/
section CrowdSharpDonor
namespace CrowdSharpPrimePatterns

private def scanDivisor (n d : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => if n % d = 0 then d else scanDivisor n (d + 1) k

private theorem scan_spec (n d k : ℕ) (hd : 2 ≤ d) (hle : d ≤ n.minFac) :
    scanDivisor n d k = if n.minFac < d + k then n.minFac else n := by
  induction k generalizing d with
  | zero => simp only [scanDivisor, Nat.add_zero, ite_eq_right hle.not_gt]
  | succ k ih =>
    by_cases h : d = n.minFac
    · subst d
      rw [scanDivisor, ite_eq_left (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))]
      exact (ite_eq_left (by omega)).symm
    · have hnd : ¬ d ∣ n := fun hD => h (hle.antisymm (Nat.minFac_le_of_dvd hd hD))
      have hmod : n % d ≠ 0 := fun hr => hnd (Nat.dvd_of_mod_eq_zero hr)
      rw [scanDivisor, ite_eq_right hmod, ih (d + 1) (by omega) (by omega)]
      rw [show d + 1 + k = d + (k + 1) by omega]

def primeCheck (fuel n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (scanDivisor n 2 fuel = n)

theorem primeCheck_iff (fuel n : ℕ) (hbound : n < (2 + fuel) ^ 2) :
    primeCheck fuel n = true ↔ n.Prime := by
  by_cases hn : 2 ≤ n
  · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hmin : scanDivisor n 2 fuel = n.minFac := by
      rw [scan_spec n 2 fuel le_rfl hp.two_le]
      split_ifs with hd
      · rfl
      · by_contra h
        have hn' : ¬ n.Prime := fun hP => h hP.minFac_eq.symm
        have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hn'
        exact (not_lt_of_ge ((Nat.pow_le_pow_left (Nat.le_of_not_gt hd) 2).trans hs)) hbound
    simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq, hmin, hn, true_and, Nat.prime_def_minFac]
  · simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq, hn, false_and, Nat.prime_def_minFac]

def patternCheck (fuel : ℕ) (offsets : List ℕ) (n : ℕ) : Bool :=
  offsets.all (fun d => primeCheck fuel (n + d))

theorem patternCheck_iff (fuel : ℕ) (offsets : List ℕ) (n : ℕ)
    (h : ∀ d ∈ offsets, n + d < (2 + fuel) ^ 2) :
    patternCheck fuel offsets n = true ↔ ∀ d ∈ offsets, (n + d).Prime := by
  rw [patternCheck, List.all_eq_true]
  exact ⟨fun hp d hd => (primeCheck_iff _ _ (h d hd)).1 (hp d hd),
    fun hp d hd => (primeCheck_iff _ _ (h d hd)).2 (hp d hd)⟩

def matching (test : ℕ → Bool) (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => if test (a + k) then (a + k) :: matching test a k else matching test a k

theorem matching_spec (test : ℕ → Bool) (a k n : ℕ) :
    n ∈ matching test a k ↔ a ≤ n ∧ n < a + k ∧ test n = true := by
  induction k with
  | zero =>
    exact ⟨fun h => (List.not_mem_nil h).elim, fun h => by omega⟩
  | succ k ih =>
    rw [matching]
    by_cases ht : test (a + k) = true
    · rw [ite_eq_left ht]
      constructor
      · intro h
        rcases List.mem_cons.mp h with hEq | hRest
        · subst n
          exact ⟨by omega, by omega, ht⟩
        · obtain ⟨hl, hu, hT⟩ := ih.mp hRest
          exact ⟨hl, by omega, hT⟩
      · rintro ⟨hl, hu, hT⟩
        by_cases hEq : n = a + k
        · exact List.mem_cons.mpr (.inl hEq)
        · exact List.mem_cons.mpr (.inr (ih.mpr ⟨hl, by omega, hT⟩))
    · rw [ite_eq_right ht, ih]
      constructor
      · rintro ⟨hl, hu, hT⟩
        exact ⟨hl, by omega, hT⟩
      · rintro ⟨hl, hu, hT⟩
        have hne : n ≠ a + k := fun hEq => ht (hEq ▸ hT)
        exact ⟨hl, by omega, hT⟩

theorem filter_matches {P : ℕ → Prop} [DecidablePred P] (test : ℕ → Bool)
    (a b k : ℕ) (he : a + k = b + 1)
    (hs : ∀ n ∈ Finset.Icc a b, test n = true ↔ P n) :
    (Finset.Icc a b).filter P = (matching test a k).toFinset := by
  ext n
  rw [Finset.mem_filter, List.mem_toFinset, matching_spec]
  constructor
  · rintro ⟨hn, hP⟩
    have h := Finset.mem_Icc.mp hn
    exact ⟨h.1, by omega, (hs n hn).2 hP⟩
  · rintro ⟨hl, hu, hT⟩
    have hn : n ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hl, by omega⟩
    exact ⟨hn, (hs n hn).1 hT⟩

theorem pairFilter (gap fuel a b k : ℕ) (he : a + k = b + 1) (h : b + gap < (2 + fuel) ^ 2) :
    ((Finset.Icc a b).filter (fun p => p.Prime ∧ (p + gap).Prime)) =
      (matching (patternCheck fuel [0, gap]) a k).toFinset := by
  apply filter_matches _ _ _ _ he
  intro p hp
  have hp' := (Finset.mem_Icc.mp hp).2
  rw [patternCheck_iff _ _ _ (fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Nat.add_zero]

example : ((Finset.Icc 2 10).filter (fun p => p.Prime ∧ (p + 4).Prime)).card = 2 := by
  rw [pairFilter 4 2 2 10 9 (by decide) (by decide)]
  rfl

end CrowdSharpPrimePatterns
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b37-cousin-prime-pairs-gap4-le-1000-lower/ (exclude .lake/) -/



namespace SharpBounds

/-- Polignac Gap-4 Cousin Prime Count π₄(1000) = #{p ≤ 996 : p and p + 4 Prime} ≥ C (`pi_4(1000) = |{p <= 996 prime : p + 4 prime}| >= C  (exact count = 41 cousin pairs)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 2 996).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 4))).card : ℕ) : ℝ)

set_option maxRecDepth 20000

theorem target_bound : target_pred (41) := by
  unfold target_pred
  rw [CrowdSharpPrimePatterns.pairFilter 4 31 2 996 995 (by decide) (by decide)]
  change 41 ≤ ((CrowdSharpPrimePatterns.matching (CrowdSharpPrimePatterns.patternCheck 31 [0, 4]) 2 995).toFinset.card : ℝ)
  have hc : (CrowdSharpPrimePatterns.matching (CrowdSharpPrimePatterns.patternCheck 31 [0, 4]) 2 995) = [967, 937, 907, 883, 877, 859, 853, 823, 769, 757, 739, 673, 643, 613, 499, 487, 463, 457, 439, 397, 379, 349, 313, 307, 277, 229, 223, 193, 163, 127, 109, 103, 97, 79, 67, 43, 37, 19, 13, 7, 3] := by
    rfl
  rw [hc]
  have hn : ([967, 937, 907, 883, 877, 859, 853, 823, 769, 757, 739, 673, 643, 613, 499, 487, 463, 457, 439, 397, 379, 349, 313, 307, 277, 229, 223, 193, 163, 127, 109, 103, 97, 79, 67, 43, 37, 19, 13, 7, 3] : List ℕ).toFinset.card = 41 := by decide
  rw [hn]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
