import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Almost-Prime P₂ Count Floor min_{3≤n≤30} #{n² < m < n² + n : Ω(m) ≤ 2} ≥ C (Halberstam–Richert √x Window) (`min_{3 <= n <= 30} |{n^2 < m < n^2 + n : m prime or m = p*q}| >= C  (1 -> sharp 3 at n = 3: {10, 11})`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 2 30, C ≤ ((((Finset.Icc (n ^ 2 + 1) (n ^ 2 + n - 1)).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p * q = m)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private def smallFactorial : ℕ := 1551118753287382280224243016469303211063259720016986112000000000000
set_option maxRecDepth 4096 in
private theorem smallFactorial_value : (51 : ℕ).factorial = smallFactorial := by decide +kernel

-- The finite certificate uses fast coprimality tests for 51 < n < 52².
private def primeTest (n : ℕ) : Bool :=
  if 51 < n ∧ n < 2704 then decide (n.Coprime smallFactorial)
  else decide (2 ≤ n ∧ n.minFac = n)

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  by_cases hb : 51 < n ∧ n < 2704
  · rw [primeTest, ite_eq_left hb, decide_eq_true_eq, ← smallFactorial_value,
      Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro h
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      nlinarith only [hs, hb.2, Nat.mul_self_le_mul_self (show 52 ≤ n.minFac by omega)]
    · intro hp
      simpa only [hp.minFac_eq] using hb.1
  · simp only [primeTest, ite_eq_right hb, decide_eq_true_eq, Nat.prime_def_minFac]

private def p2Test (m : ℕ) : Bool :=
  primeTest m || (primeTest m.minFac && primeTest (m / m.minFac))

private def p2 (m : ℕ) : Prop :=
  m.Prime ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, p.Prime ∧ q.Prime ∧ p * q = m

private theorem p2_sound (m : ℕ) (h : p2Test m = true) : p2 m := by
  simp only [p2Test, Bool.or_eq_true, Bool.and_eq_true, prime_correct] at h
  rcases h with hp | ⟨hp, hq⟩
  · exact Or.inl hp
  · have hdiv := Nat.minFac_dvd m
    have hm := Nat.mul_div_cancel' hdiv
    have hmpos : 0 < m := hm ▸ Nat.mul_pos hp.pos hq.pos
    have hqdiv : m / m.minFac ∣ m := ⟨m.minFac, by rw [Nat.mul_comm]; exact hm.symm⟩
    exact Or.inr ⟨m.minFac, Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_of_dvd hmpos hdiv⟩,
      m / m.minFac, Finset.mem_Icc.mpr ⟨Nat.minFac_le_of_dvd hq.two_le hqdiv, Nat.le_of_dvd hmpos hqdiv⟩,
      hp, hq, hm⟩

private def hits (lo hi : ℕ) : List ℕ :=
  (List.range' lo (hi + 1 - lo)).filter p2Test

private theorem card_of_hits (lo hi k : ℕ) (P : ℕ → Prop) (d : DecidablePred P)
    (hP : ∀ m, p2 m → P m) (hk : k ≤ (hits lo hi).length) :
    k ≤ (@Finset.filter ℕ P d (Finset.Icc lo hi)).card := by
  letI : DecidablePred P := d
  have hn : (List.range' lo (hi + 1 - lo)).Nodup := List.nodup_range'
  have hsubset : (hits lo hi).toFinset ⊆ (Finset.Icc lo hi).filter P := by
    intro m hm
    obtain ⟨hRange, hTest⟩ := List.mem_filter.mp (List.mem_toFinset.mp hm)
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hRange
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hP _ (p2_sound _ hTest)⟩
  have hcard : (hits lo hi).toFinset.card = (hits lo hi).length :=
    List.toFinset_card_of_nodup (hn.filter p2Test)
  rw [← hcard] at hk
  exact hk.trans (Finset.card_le_card hsubset)

private def windowOK (n : ℕ) : Bool := decide (1 ≤ (hits (n ^ 2 + 1) (n ^ 2 + n - 1)).length)

set_option maxRecDepth 4096 in
private theorem windowsOK : (List.range' 2 29).all windowOK = true := by decide +kernel

theorem target_bound : target_pred (1 : ℝ) := by
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  have hmem : n ∈ List.range' 2 29 := List.mem_range'.mpr ⟨n - 2, by omega, by omega⟩
  have h := of_decide_eq_true (List.all_eq_true.mp windowsOK n hmem)
  apply (Nat.cast_le (α := ℝ)).2
  refine card_of_hits _ _ _ _ _ ?_ h
  exact fun _ h => h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
