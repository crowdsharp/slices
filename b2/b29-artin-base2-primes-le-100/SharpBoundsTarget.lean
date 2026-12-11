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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ar/b29-artin-base2-primes-le-100/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Certified count `≥ C` of odd primes `p ≤ 100` for which `2` has multiplicative order `p - 1` mod `p` (`C = 12` exact). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 3 100).filter (fun p =>
    Nat.Prime p ∧ orderOf (2 : ZMod p) = p - 1)).card : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (12) := by
  unfold target_pred
  have filterIntro {Q : ℕ → Prop} {inst : DecidablePred Q} {s : Finset ℕ} {x : ℕ}
      (h : x ∈ s ∧ Q x) : x ∈ @Finset.filter ℕ Q inst s :=
    (@Finset.mem_filter ℕ Q inst s x).mpr h
  have h3 : orderOf (2:ZMod 3) = 2 := by
    change orderOf (2:ZMod 3) = 2
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 2) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl <;> decide
  have h5 : orderOf (2:ZMod 5) = 4 := by
    change orderOf (2:ZMod 5) = 4
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 4) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h11 : orderOf (2:ZMod 11) = 10 := by
    change orderOf (2:ZMod 11) = 10
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 10) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h13 : orderOf (2:ZMod 13) = 12 := by
    change orderOf (2:ZMod 13) = 12
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 12) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h19 : orderOf (2:ZMod 19) = 18 := by
    change orderOf (2:ZMod 19) = 18
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 18) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h29 : orderOf (2:ZMod 29) = 28 := by
    change orderOf (2:ZMod 29) = 28
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 28) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h37 : orderOf (2:ZMod 37) = 36 := by
    change orderOf (2:ZMod 37) = 36
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 36) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h53 : orderOf (2:ZMod 53) = 52 := by
    change orderOf (2:ZMod 53) = 52
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 52) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h59 : orderOf (2:ZMod 59) = 58 := by
    change orderOf (2:ZMod 59) = 58
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 58) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h61 : orderOf (2:ZMod 61) = 60 := by
    change orderOf (2:ZMod 61) = 60
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 60) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h67 : orderOf (2:ZMod 67) = 66 := by
    change orderOf (2:ZMod 67) = 66
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 66) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h83 : orderOf (2:ZMod 83) = 82 := by
    change orderOf (2:ZMod 83) = 82
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 82) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  let S : Finset ℕ := {3, 5, 11, 13, 19, 29, 37, 53, 59, 61, 67, 83}
  have hS : S ⊆ (Finset.Icc 3 100).filter (fun p => Nat.Prime p ∧ orderOf (2:ZMod p)=p-1) := by
    intro p hp
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,h3⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,h5⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,h11⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,h13⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,h19⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,h29⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,h37⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,h53⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,h59⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,h61⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,h67⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,h83⟩
  have h := Finset.card_le_card hS
  rw [show S.card = 12 by decide] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
