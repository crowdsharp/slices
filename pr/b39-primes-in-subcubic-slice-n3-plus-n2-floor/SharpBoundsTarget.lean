import Mathlib.Data.Nat.Prime.Factorial
/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pr/b39-primes-in-subcubic-slice-n3-plus-n2-floor/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Sub-Cubic Short-Slice Prime Floor: Every [n³, n³ + n²] (5 ≤ n ≤ 25) Contains ≥ C Primes (`min_{5 <= n <= 25} |{p in [n^3, n^3 + n^2] : p prime}| >= C  (sharp min = 5 primes at n = 5: [125, 150])`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 5 ≤ n ∧ n ≤ 25 → C ≤ ((((Finset.Icc (n ^ 3) (n ^ 3 + n ^ 2)).filter Nat.Prime).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

private def smallFactorial : ℕ := 385620482362580421735677065923463640617493109590223590278828403276373402575165543560686168588507361534030051833058916347592172932262498857766114955245039357760034644709279247692495585280000000000000000000000000000000
private theorem smallFactorial_value : (128 : ℕ).factorial = smallFactorial := by decide +kernel

-- The finite certificate uses fast coprimality tests for 128 < n < 129².
private def primeTest (n : ℕ) : Bool :=
  if 128 < n ∧ n < 16641 then decide (n.Coprime smallFactorial)
  else decide (2 ≤ n ∧ n.minFac = n)

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  by_cases hb : 128 < n ∧ n < 16641
  · rw [primeTest, ite_eq_left hb, decide_eq_true_eq, ← smallFactorial_value,
      Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro h
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      nlinarith only [hs, hb.2, Nat.mul_self_le_mul_self (show 129 ≤ n.minFac by omega)]
    · intro hp
      simpa only [hp.minFac_eq] using hb.1
  · simp only [primeTest, ite_eq_right hb, decide_eq_true_eq, Nat.prime_def_minFac]

private def sliceRow (n : ℕ) : List ℕ :=
  (#[
  [127, 131, 137, 139, 149],
  [223, 227, 229, 233, 239],
  [347, 349, 353, 359, 367],
  [521, 523, 541, 547, 557],
  [733, 739, 743, 751, 757],
  [1009, 1013, 1019, 1021, 1031],
  [1361, 1367, 1373, 1381, 1399],
  [1733, 1741, 1747, 1753, 1759],
  [2203, 2207, 2213, 2221, 2237],
  [2749, 2753, 2767, 2777, 2789],
  [3389, 3391, 3407, 3413, 3433],
  [4099, 4111, 4127, 4129, 4133],
  [4919, 4931, 4933, 4937, 4943],
  [5839, 5843, 5849, 5851, 5857],
  [6863, 6869, 6871, 6883, 6899],
  [8009, 8011, 8017, 8039, 8053],
  [9277, 9281, 9283, 9293, 9311],
  [10651, 10657, 10663, 10667, 10687],
  [12197, 12203, 12211, 12227, 12239],
  [13829, 13831, 13841, 13859, 13873],
  [15629, 15641, 15643, 15647, 15649]
  ] : Array (List ℕ))[n - 5]!

private def inSlice (n p : ℕ) : Bool :=
  decide (n ^ 3 ≤ p ∧ p ≤ n ^ 3 + n ^ 2) && primeTest p

private def sliceOK (n : ℕ) : Bool :=
  decide ((sliceRow n).length = 5 ∧ (sliceRow n).Nodup) && (sliceRow n).all (inSlice n)

private theorem slicesCertified : (List.range' 5 21).all sliceOK = true := by decide +kernel

theorem target_bound : target_pred 5 := by
  intro n hn
  have hn' : n ∈ List.range' 5 21 := List.mem_range'.mpr ⟨n - 5, by omega, by omega⟩
  have cert := List.all_eq_true.mp slicesCertified n hn'
  simp only [sliceOK, Bool.and_eq_true, decide_eq_true_eq] at cert
  have hs : (sliceRow n).toFinset ⊆ (Finset.Icc (n ^ 3) (n ^ 3 + n ^ 2)).filter Nat.Prime := by
    intro p hp
    have h := List.all_eq_true.mp cert.2 p (List.mem_toFinset.mp hp)
    simp only [inSlice, Bool.and_eq_true, decide_eq_true_eq, prime_correct] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr h.1, h.2⟩
  have h := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup cert.1.2, cert.1.1] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
