/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under br/b40-brun-partial-sum-le-500-lower/ (exclude .lake/) -/

import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/- @donor: finite-twin-prime-reciprocal-certificate | Checks twin-prime lists in any natural interval for exact finite reciprocal sums. -/
section CrowdSharpDonor
namespace TwinPrimePrefix

private def smallFactorial : ℕ := 263130836933693530167218012160000000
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

private def checkedTwin (n : ℕ) : Bool := primeTest n && primeTest (n + 2)

private theorem checkedTwin_spec (n : ℕ) : checkedTwin n = true ↔ n.Prime ∧ (n + 2).Prime := by
  simp only [checkedTwin, Bool.and_eq_true, prime_correct]

private def matching (test : ℕ → Bool) (a k : ℕ) : List ℕ :=
  ((List.range' a k).reverse).filter test

private theorem matching_spec (test : ℕ → Bool) (a k n : ℕ) :
    n ∈ matching test a k ↔ a ≤ n ∧ n < a + k ∧ test n = true := by
  simp only [matching, List.mem_filter, List.mem_reverse, List.mem_range', one_mul]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, ht⟩
    exact ⟨by omega, by omega, ht⟩
  · rintro ⟨ha, hk, ht⟩
    exact ⟨⟨n - a, by omega, by omega⟩, ht⟩

private theorem filter_matches {P : ℕ → Prop} [DecidablePred P] (test : ℕ → Bool)
    (a b k : ℕ) (he : a+k=b+1)
    (hs : ∀ n ∈ Finset.Icc a b, test n = true ↔ P n) :
    ((Finset.Icc a b).filter P) = (matching test a k).toFinset := by
  ext n
  rw [Finset.mem_filter,List.mem_toFinset,matching_spec]
  constructor
  · rintro ⟨hn,hP⟩
    have h := Finset.mem_Icc.mp hn
    exact ⟨h.1,by omega,(hs n hn).2 hP⟩
  · rintro ⟨hl,hu,hT⟩
    have hn : n ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hl,by omega⟩
    exact ⟨hn,(hs n hn).1 hT⟩

theorem filter_eq_list (first last length : ℕ) (h : first + length = last + 1) :
    ((Finset.Icc first last).filter (fun p => p.Prime ∧ (p + 2).Prime)) =
      (matching checkedTwin first length).toFinset :=
  filter_matches checkedTwin first last length h (fun p _ => checkedTwin_spec p)

example :
    ((Finset.Icc 3 7).filter (fun p => p.Prime ∧ (p + 2).Prime)) =
      ([5, 3] : List ℕ).toFinset := by
  rw [filter_eq_list 3 7 5 (by decide)]
  have h : matching checkedTwin 3 5 = [5, 3] := by decide +kernel
  rw [h]

end TwinPrimePrefix
end CrowdSharpDonor
/- @end_donor -/

namespace SharpBounds

/-- Finite Twin-Prime Reciprocal Prefix B₂(500) = ∑_{p ≤ 500, p+2 Prime} (1/p + 1/(p+2)) ≥ C (`sum_{3 <= p <= 500, p and p+2 prime} (1/p + 1/(p + 2)) >= C  (29/20 = 1.45 -> 1.48606079...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 3 500).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2))).sum (fun p => (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ)))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1200000 in
theorem target_bound : target_pred (745661938698866486743066050804856829362497845146578469797128792986463855914571274159246397543436/501770817656007098371310378945804156789300918144622266265055082643941829732671775643772641420065) := by
  unfold target_pred
  rw [TwinPrimePrefix.filter_eq_list 3 500 498 (by decide)]
  have listed : TwinPrimePrefix.matching TwinPrimePrefix.checkedTwin 3 498 =
      [461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by decide +kernel
  have unique : ([461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] : List ℕ).Nodup := by decide
  rw [listed, List.sum_toFinset _ unique]
  norm_num [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
