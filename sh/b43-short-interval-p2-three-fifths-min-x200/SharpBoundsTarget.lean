import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

/- @donor: almost-prime-window-certificate | Certify lower counts of primes and products of two primes in finite intervals -/
namespace CrowdSharpP2

private def smallFactorial : ℕ := 263130836933693530167218012160000000
set_option maxRecDepth 4096 in
private theorem smallFactorial_value : (32 : ℕ).factorial = smallFactorial := by decide +kernel

-- The finite certificate uses fast coprimality tests for 32 < n < 33².
private def primeTest (n : ℕ) : Bool :=
  if 32 < n ∧ n < 1089 then decide (n.Coprime smallFactorial)
  else decide (2 ≤ n ∧ n.minFac = n)

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  by_cases hb : 32 < n ∧ n < 1089
  · rw [primeTest, ite_eq_left hb, decide_eq_true_eq, ← smallFactorial_value,
      Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro h
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      nlinarith only [hs, hb.2, Nat.mul_self_le_mul_self (show 33 ≤ n.minFac by omega)]
    · intro hp
      simpa only [hp.minFac_eq] using hb.1
  · simp only [primeTest, ite_eq_right hb, decide_eq_true_eq, Nat.prime_def_minFac]

def p2Test (m : ℕ) : Bool :=
  primeTest m || (primeTest m.minFac && primeTest (m / m.minFac))

def p2 (m : ℕ) : Prop :=
  m.Prime ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, p.Prime ∧ q.Prime ∧ p * q = m

theorem p2_sound (m : ℕ) (h : p2Test m = true) : p2 m := by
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

def hits (lo hi : ℕ) : List ℕ :=
  (List.range' lo (hi + 1 - lo)).filter p2Test

theorem card_of_hits (lo hi k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ m, p2 m → P m) (hk : k ≤ (hits lo hi).length) :
    k ≤ ((Finset.Icc lo hi).filter P).card := by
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

example : p2 15 := p2_sound 15 (by decide +kernel)

end CrowdSharpP2
/- @end_donor -/


open Classical

namespace SharpBounds

/-- Minimum P₂ Count in Exponent-3/5 Windows [x, x + ⌊x^{3/5}⌋] Across 50 ≤ x ≤ 200 (≥ C) (`min_{50 <= x <= 200, h^5 <= x^3 < (h+1)^5} |{x <= m <= x + h : Omega(m) <= 2}| >= C  (3 -> sharp 6)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x ∈ Finset.Icc 50 200, ∀ h ∈ Finset.Icc 1 30, h ^ 5 ≤ x ^ 3 ∧ x ^ 3 < (h + 1) ^ 5 → C ≤ ((((Finset.Icc x (x + h)).filter (fun m => Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, Nat.Prime p ∧ p ∣ m ∧ Nat.Prime (m / p))).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
open CrowdSharpP2

private noncomputable def shortSet (x h : ℕ) : Finset ℕ :=
  (Finset.Icc x (x + h)).filter (fun m => m.Prime ∨ ∃ p ∈ Finset.Icc 2 m, p.Prime ∧ p ∣ m ∧ (m / p).Prime)

private def span (x : ℕ) : ℕ :=
  (#[
  10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16,
  16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20,
  20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23,
  23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24
  ] : Array ℕ)[x - 50]!

private def windowOK (x : ℕ) : Bool :=
  decide (span x ^ 5 ≤ x ^ 3 ∧ 6 ≤ (hits x (x + span x)).length)

set_option maxRecDepth 4096 in
private theorem windowsOK : (List.range' 50 151).all windowOK = true := by decide +kernel

private theorem rankWindow (x : ℕ) (hl : 50 ≤ x) (hu : x ≤ 200) :
    ∃ j : ℕ, j ^ 5 ≤ x ^ 3 ∧ 6 ≤ (shortSet x j).card := by
  have hx : x ∈ List.range' 50 151 := List.mem_range'.mpr ⟨x - 50, by omega, by omega⟩
  have h : span x ^ 5 ≤ x ^ 3 ∧ 6 ≤ (hits x (x + span x)).length :=
    of_decide_eq_true (List.all_eq_true.mp windowsOK x hx)
  refine ⟨span x, h.1, card_of_hits _ _ _ _ ?_ h.2⟩
  intro m hm
  rcases hm with hp | ⟨p, hpm, q, _, hp, hq, rfl⟩
  · exact Or.inl hp
  · exact Or.inr ⟨p, hpm, hp, ⟨q, rfl⟩, by simpa only [Nat.mul_div_cancel_left _ hp.pos] using hq⟩

theorem target_bound : target_pred (6 : ℝ) := by
  intro x hx h hh hhpow
  obtain ⟨_,h₁⟩ := hhpow
  obtain ⟨hx₀,hx₁⟩ := Finset.mem_Icc.mp hx
  obtain ⟨j,hj,hcard⟩ := rankWindow x hx₀ hx₁
  have hjh : j ≤ h := by
    by_contra! hg
    have ht : (h+1)^5 ≤ j^5 := Nat.pow_le_pow_left (by omega) _
    omega
  have hh1 : shortSet x j ⊆ shortSet x h := by
    apply Finset.filter_subset_filter
    exact Finset.Icc_subset_Icc le_rfl (Nat.add_le_add_left hjh _)
  change (6 : ℝ) ≤ ((shortSet x h).card : ℝ)
  exact (Nat.cast_le (α := ℝ)).2 (hcard.trans (Finset.card_le_card hh1))
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
