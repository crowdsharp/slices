import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/- @donor: structural-prime-pattern-chunks | Composes exact prime pattern lists from consecutive windows with checked local trial division. -/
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


theorem matching_append (test : ℕ → Bool) (a k l : ℕ) :
    matching test a (k+l) = matching test (a+k) l ++ matching test a k := by
  induction l with
  | zero => simp only [Nat.add_zero, matching, List.nil_append]
  | succ l ih =>
    rw [Nat.add_succ, matching, matching, ← Nat.add_assoc]
    split <;> simp only [List.cons_append, ih]

end CrowdSharpPrimePatterns
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

namespace SharpBounds

/-- Certified lower bound `c` on Brun's constant `B₂` from the finite prefix `p ≤ 1000`. -/
def target_pred (c : ℝ) : Prop :=
  0 < c ∧ c ≤ ∑ p ∈ (Finset.Icc 1 1000).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)),
    ((p : ℝ)⁻¹ + ((p + 2 : ℕ) : ℝ)⁻¹)

private def twinCheck := CrowdSharpPrimePatterns.patternCheck 30 [0, 2]

private theorem twinChunk0 : CrowdSharpPrimePatterns.matching twinCheck 1 50 = [41, 29, 17, 11, 5, 3] := rfl

private theorem twinChunk1 : CrowdSharpPrimePatterns.matching twinCheck 51 50 = [71, 59] := rfl

private theorem twinChunk2 : CrowdSharpPrimePatterns.matching twinCheck 101 50 = [149, 137, 107, 101] := rfl

private theorem twinChunk3 : CrowdSharpPrimePatterns.matching twinCheck 151 50 = [197, 191, 179] := rfl

private theorem twinChunk4 : CrowdSharpPrimePatterns.matching twinCheck 201 50 = [239, 227] := rfl

private theorem twinChunk5 : CrowdSharpPrimePatterns.matching twinCheck 251 50 = [281, 269] := rfl

private theorem twinChunk6 : CrowdSharpPrimePatterns.matching twinCheck 301 50 = [347, 311] := rfl

private theorem twinChunk7 : CrowdSharpPrimePatterns.matching twinCheck 351 50 = [] := rfl

private theorem twinChunk8 : CrowdSharpPrimePatterns.matching twinCheck 401 50 = [431, 419] := rfl

private theorem twinChunk9 : CrowdSharpPrimePatterns.matching twinCheck 451 50 = [461] := rfl

private theorem twinChunk10 : CrowdSharpPrimePatterns.matching twinCheck 501 50 = [521] := rfl

private theorem twinChunk11 : CrowdSharpPrimePatterns.matching twinCheck 551 50 = [599, 569] := rfl

private theorem twinChunk12 : CrowdSharpPrimePatterns.matching twinCheck 601 50 = [641, 617] := rfl

private theorem twinChunk13 : CrowdSharpPrimePatterns.matching twinCheck 651 50 = [659] := rfl

private theorem twinChunk14 : CrowdSharpPrimePatterns.matching twinCheck 701 50 = [] := rfl

private theorem twinChunk15 : CrowdSharpPrimePatterns.matching twinCheck 751 50 = [] := rfl

private theorem twinChunk16 : CrowdSharpPrimePatterns.matching twinCheck 801 50 = [827, 821, 809] := rfl

private theorem twinChunk17 : CrowdSharpPrimePatterns.matching twinCheck 851 50 = [881, 857] := rfl

private theorem twinChunk18 : CrowdSharpPrimePatterns.matching twinCheck 901 50 = [] := rfl

private theorem twinChunk19 : CrowdSharpPrimePatterns.matching twinCheck 951 50 = [] := rfl

private theorem twinAccum0 : CrowdSharpPrimePatterns.matching twinCheck 1 50 = [41, 29, 17, 11, 5, 3] := twinChunk0

private theorem twinAccum1 : CrowdSharpPrimePatterns.matching twinCheck 1 100 = [71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 51 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 50 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 50 50
    _ = _ := by simp only [twinChunk1, twinAccum0, List.cons_append, List.nil_append]

private theorem twinAccum2 : CrowdSharpPrimePatterns.matching twinCheck 1 150 = [149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 101 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 100 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 100 50
    _ = _ := by simp only [twinChunk2, twinAccum1, List.cons_append, List.nil_append]

private theorem twinAccum3 : CrowdSharpPrimePatterns.matching twinCheck 1 200 = [197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 151 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 150 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 150 50
    _ = _ := by simp only [twinChunk3, twinAccum2, List.cons_append, List.nil_append]

private theorem twinAccum4 : CrowdSharpPrimePatterns.matching twinCheck 1 250 = [239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 201 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 200 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 200 50
    _ = _ := by simp only [twinChunk4, twinAccum3, List.cons_append, List.nil_append]

private theorem twinAccum5 : CrowdSharpPrimePatterns.matching twinCheck 1 300 = [281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 251 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 250 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 250 50
    _ = _ := by simp only [twinChunk5, twinAccum4, List.cons_append, List.nil_append]

private theorem twinAccum6 : CrowdSharpPrimePatterns.matching twinCheck 1 350 = [347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 301 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 300 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 300 50
    _ = _ := by simp only [twinChunk6, twinAccum5, List.cons_append, List.nil_append]

private theorem twinAccum7 : CrowdSharpPrimePatterns.matching twinCheck 1 400 = [347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 351 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 350 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 350 50
    _ = _ := by simp only [twinChunk7, twinAccum6, List.cons_append, List.nil_append]

private theorem twinAccum8 : CrowdSharpPrimePatterns.matching twinCheck 1 450 = [431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 401 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 400 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 400 50
    _ = _ := by simp only [twinChunk8, twinAccum7, List.cons_append, List.nil_append]

private theorem twinAccum9 : CrowdSharpPrimePatterns.matching twinCheck 1 500 = [461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 451 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 450 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 450 50
    _ = _ := by simp only [twinChunk9, twinAccum8, List.cons_append, List.nil_append]

private theorem twinAccum10 : CrowdSharpPrimePatterns.matching twinCheck 1 550 = [521, 461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 501 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 500 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 500 50
    _ = _ := by simp only [twinChunk10, twinAccum9, List.cons_append, List.nil_append]

private theorem twinAccum11 : CrowdSharpPrimePatterns.matching twinCheck 1 600 = [599, 569, 521, 461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 551 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 550 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 550 50
    _ = _ := by simp only [twinChunk11, twinAccum10, List.cons_append, List.nil_append]

private theorem twinAccum12 : CrowdSharpPrimePatterns.matching twinCheck 1 650 = [641, 617, 599, 569, 521, 461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 601 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 600 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 600 50
    _ = _ := by simp only [twinChunk12, twinAccum11, List.cons_append, List.nil_append]

private theorem twinAccum13 : CrowdSharpPrimePatterns.matching twinCheck 1 700 = [659, 641, 617, 599, 569, 521, 461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 651 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 650 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 650 50
    _ = _ := by simp only [twinChunk13, twinAccum12, List.cons_append, List.nil_append]

private theorem twinAccum14 : CrowdSharpPrimePatterns.matching twinCheck 1 750 = [659, 641, 617, 599, 569, 521, 461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 701 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 700 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 700 50
    _ = _ := by simp only [twinChunk14, twinAccum13, List.cons_append, List.nil_append]

private theorem twinAccum15 : CrowdSharpPrimePatterns.matching twinCheck 1 800 = [659, 641, 617, 599, 569, 521, 461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 751 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 750 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 750 50
    _ = _ := by simp only [twinChunk15, twinAccum14, List.cons_append, List.nil_append]

private theorem twinAccum16 : CrowdSharpPrimePatterns.matching twinCheck 1 850 = [827, 821, 809, 659, 641, 617, 599, 569, 521, 461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 801 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 800 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 800 50
    _ = _ := by simp only [twinChunk16, twinAccum15, List.cons_append, List.nil_append]

private theorem twinAccum17 : CrowdSharpPrimePatterns.matching twinCheck 1 900 = [881, 857, 827, 821, 809, 659, 641, 617, 599, 569, 521, 461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 851 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 850 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 850 50
    _ = _ := by simp only [twinChunk17, twinAccum16, List.cons_append, List.nil_append]

private theorem twinAccum18 : CrowdSharpPrimePatterns.matching twinCheck 1 950 = [881, 857, 827, 821, 809, 659, 641, 617, 599, 569, 521, 461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 901 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 900 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 900 50
    _ = _ := by simp only [twinChunk18, twinAccum17, List.cons_append, List.nil_append]

private theorem twinAccum19 : CrowdSharpPrimePatterns.matching twinCheck 1 1000 = [881, 857, 827, 821, 809, 659, 641, 617, 599, 569, 521, 461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by
  calc
    _ = CrowdSharpPrimePatterns.matching twinCheck 951 50 ++ CrowdSharpPrimePatterns.matching twinCheck 1 950 :=
      CrowdSharpPrimePatterns.matching_append twinCheck 1 950 50
    _ = _ := by simp only [twinChunk19, twinAccum18, List.cons_append, List.nil_append]

set_option maxRecDepth 6000 in
private theorem exactPrefix :
    (∑ p ∈ (Finset.Icc 1 1000).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)),
      ((p : ℝ)⁻¹ + ((p + 2 : ℕ) : ℝ)⁻¹)) = (289727844677230951674328324519671053099749060227664564158027470697817134185697406678243338281801455859479887855358576654475913061114067421999675884313670407772 / 190857476129236656474568798111487404644877300851671758298731841876722162936763618260858518623939482283450421978932728735524913023500376921453969050177757338655 : ℝ) := by
  rw [CrowdSharpPrimePatterns.pairFilter 2 30 1 1000 1000 (by decide) (by decide)]
  have ht : CrowdSharpPrimePatterns.matching (CrowdSharpPrimePatterns.patternCheck 30 [0, 2]) 1 1000 = [881, 857, 827, 821, 809, 659, 641, 617, 599, 569, 521, 461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := twinAccum19
  rw [ht]
  have hset : ([881, 857, 827, 821, 809, 659, 641, 617, 599, 569, 521, 461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] : List ℕ).toFinset = ({3, 5, 11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269, 281, 311, 347, 419, 431, 461, 521, 569, 599, 617, 641, 659, 809, 821, 827, 857, 881} : Finset ℕ) := by decide
  rw [hset]
  norm_num [Finset.sum_insert, Finset.mem_insert, Finset.sum_singleton]

theorem target_bound : target_pred (289727844677230951674328324519671053099749060227664564158027470697817134185697406678243338281801455859479887855358576654475913061114067421999675884313670407772/190857476129236656474568798111487404644877300851671758298731841876722162936763618260858518623939482283450421978932728735524913023500376921453969050177757338655) := by
  unfold target_pred
  rw [exactPrefix]
  constructor <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
