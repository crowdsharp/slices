module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ar/b32-artin-max-least-prim-root-le-100/ (exclude .lake/) -/


namespace SharpBounds

/-- Upper bound `C` (`C = 7` exact) on the least primitive root `g(p)` across all primes `p ≤ 100`. -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ p : ℕ, Nat.Prime p → p ≤ 100 →
    ∃ g : ℕ, 1 ≤ g ∧ (g : ℝ) ≤ C ∧ orderOf (g : ZMod p) = p - 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (7) := by
  unfold target_pred
  refine ⟨by norm_num,?_⟩
  intro p hp hBound
  have hL : 2 ≤ p := hp.two_le
  interval_cases p <;> norm_num at hp
  · refine ⟨1,by decide,by norm_num,?_⟩
    exact orderOf_one
  · refine ⟨2,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 2) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl <;> decide
  · refine ⟨2,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 4) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  · refine ⟨3,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 6) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  · refine ⟨2,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 10) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  · refine ⟨2,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 12) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  · refine ⟨3,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 16) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨2,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 18) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  · refine ⟨5,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 22) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  · refine ⟨2,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 28) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  · refine ⟨3,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 30) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  · refine ⟨2,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 36) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨6,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 40) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨3,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 42) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  · refine ⟨5,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 46) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  · refine ⟨2,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 52) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  · refine ⟨2,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 58) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  · refine ⟨2,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 60) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨2,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 66) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  · refine ⟨7,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 70) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  · refine ⟨5,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 72) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨3,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 78) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  · refine ⟨2,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 82) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  · refine ⟨3,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 88) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨5,by decide,by norm_num,?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 96) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
