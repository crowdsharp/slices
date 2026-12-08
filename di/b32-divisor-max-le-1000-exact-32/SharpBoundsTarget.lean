/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b32-divisor-max-le-1000-exact-32/ (or sharded slices/di/b32-divisor-max-le-1000-exact-32/; exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Exact maximum divisor count `d(n) ≤ C` on `[1, 1000]` (`C = 32`, attained at `n = 840`). -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 1000 → (n.divisors.card : ℝ) ≤ C

end SharpBounds

namespace SharpBounds


-- At most nine prime factors occur below 1001. Each candidate list is
-- checked independently for primality, product, and divisor count.
private def factors : ℕ → ℕ → List ℕ
  | 0, n => [n]
  | k+1, n =>
    if n = 1 then []
    else match [2,3,5,7,11,13,17,19,23,29,31].find? (fun p => n % p == 0) with
      | none => [n]
      | some p => p :: factors k (n/p)

private def countFrom (l : List ℕ) : ℕ := ∏ p ∈ l.toFinset, (l.count p + 1)

private def primeCheck (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 1000) &&
    (List.range 30).all (fun j => decide (p = j+2 ∨ ¬(j+2) ∣ p))

private theorem primeCheck_sound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro m hm hmp
  have hs : p.sqrt < 32 := Nat.sqrt_lt.mpr (by omega)
  have hj := h.2 (m-2) (List.mem_range.mpr (by omega))
  rw [show m-2+2=m by omega] at hj
  exact hj.resolve_left (by intro he; subst p; have := Nat.sqrt_lt_self (by omega : 1 < m); omega)

private def check (n : ℕ) : Bool :=
  let l := factors 10 n
  decide (l.prod = n) && l.all primeCheck && decide (countFrom l ≤ 32)

set_option maxRecDepth 4000 in
private theorem certificate : (List.range 1000).all (fun i => check (i+1)) = true := by
  decide +kernel

theorem target_bound : target_pred 32 := by
  refine ⟨by norm_num, ?_⟩
  intro n hn hN
  have h := List.all_eq_true.mp certificate (n-1) (List.mem_range.mpr (by omega))
  rw [show n-1+1 = n by omega] at h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  let l := factors 10 n
  have hp : l.Perm n.primeFactorsList := Nat.primeFactorsList_unique h.1.1
    (fun p hp => primeCheck_sound (h.1.2 p hp))
  have hc : n.divisors.card = countFrom l := by
    rw [Nat.card_divisors (by omega)]
    unfold countFrom
    rw [List.toFinset_eq_of_perm _ _ hp, Nat.toFinset_factors]
    exact Finset.prod_congr rfl fun p _ => by rw [hp.count_eq p, Nat.primeFactorsList_count_eq]
  have hbound : n.divisors.card ≤ 32 := hc.trans_le h.2
  exact_mod_cast hbound

end SharpBounds

#print axioms SharpBounds.target_bound
