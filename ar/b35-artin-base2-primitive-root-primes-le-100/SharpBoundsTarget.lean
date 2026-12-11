module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ar/b35-artin-base2-primitive-root-primes-le-100/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Exact Count of Odd Primes p ≤ 100 Having g = 2 as a Primitive Root Modulo p (`#{3 <= p <= 100 prime : orderOf (2 : ZMod p) = p - 1} = C = 12`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 3 100).filter (fun p => p.Prime ∧ orderOf (2 : ZMod p) = p - 1)).card : ℝ) = C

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
  have h7 : orderOf (2:ZMod 7) = 3 := by
    change orderOf (2:ZMod 7) = 3
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 3) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl <;> decide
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
  have h17 : orderOf (2:ZMod 17) = 8 := by
    change orderOf (2:ZMod 17) = 8
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 8) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h19 : orderOf (2:ZMod 19) = 18 := by
    change orderOf (2:ZMod 19) = 18
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 18) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h23 : orderOf (2:ZMod 23) = 11 := by
    change orderOf (2:ZMod 23) = 11
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 11) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl <;> decide
  have h29 : orderOf (2:ZMod 29) = 28 := by
    change orderOf (2:ZMod 29) = 28
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 28) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h31 : orderOf (2:ZMod 31) = 5 := by
    change orderOf (2:ZMod 31) = 5
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 5) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl <;> decide
  have h37 : orderOf (2:ZMod 37) = 36 := by
    change orderOf (2:ZMod 37) = 36
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 36) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h41 : orderOf (2:ZMod 41) = 20 := by
    change orderOf (2:ZMod 41) = 20
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 20) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h43 : orderOf (2:ZMod 43) = 14 := by
    change orderOf (2:ZMod 43) = 14
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 14) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h47 : orderOf (2:ZMod 47) = 23 := by
    change orderOf (2:ZMod 47) = 23
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 23) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl <;> decide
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
  have h71 : orderOf (2:ZMod 71) = 35 := by
    change orderOf (2:ZMod 71) = 35
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 35) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h73 : orderOf (2:ZMod 73) = 9 := by
    change orderOf (2:ZMod 73) = 9
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 9) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h79 : orderOf (2:ZMod 79) = 39 := by
    change orderOf (2:ZMod 79) = 39
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 39) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h83 : orderOf (2:ZMod 83) = 82 := by
    change orderOf (2:ZMod 83) = 82
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 82) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h89 : orderOf (2:ZMod 89) = 11 := by
    change orderOf (2:ZMod 89) = 11
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 11) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl <;> decide
  have h97 : orderOf (2:ZMod 97) = 48 := by
    change orderOf (2:ZMod 97) = 48
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 48) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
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
  have hT : (Finset.Icc 3 100).filter (fun p => Nat.Prime p ∧ orderOf (2:ZMod p)=p-1) ⊆ S := by
    intro p hp
    obtain ⟨hi,hp,h⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    interval_cases p <;> (try norm_num at hp) <;>
      first | decide | norm_num [h3, h5, h7, h11, h13, h17, h19, h23, h29, h31, h37, h41, h43, h47, h53, h59, h61, h67, h71, h73, h79, h83, h89, h97] at h
  rw [Finset.Subset.antisymm hT hS, show S.card = 12 by decide]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
