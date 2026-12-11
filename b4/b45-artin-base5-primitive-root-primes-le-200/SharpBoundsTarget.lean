module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ar/b45-artin-base5-primitive-root-primes-le-200/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Artin Base-5 Primitive Root Prime Count #{3 ≤ p ≤ 200 Prime, p ≠ 5 : ord_p(5) = p − 1} ≥ C (Exact 20) (`|{3 <= p <= 200 prime, p != 5 : forall 1 <= k < p-1, 5^k != 1 (mod p)}| >= C  (17 -> sharp 20)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 200).filter (fun p => Nat.Prime p ∧ p ≠ 5 ∧ ∀ k ∈ Finset.Icc 1 (p - 2), (5 ^ k) % p ≠ 1)).card : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (20) := by
  unfold target_pred
  have noPow (p g : ℕ) (h : orderOf (g:ZMod p) = p-1) :
      ∀ k ∈ Finset.Icc 1 (p-2), g^k % p ≠ 1 := by
    intro k hk he
    have hp : 1 < p := by
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hk
      omega
    have he' : (g:ZMod p)^k = 1 := by
      have hcast := (ZMod.natCast_eq_natCast_iff' (g^k) 1 p).2 (by
        rwa [Nat.mod_eq_of_lt hp])
      simpa only [Nat.cast_pow,Nat.cast_one] using hcast
    have hd := orderOf_dvd_iff_pow_eq_one.mpr he'
    rw [h] at hd
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hk
    have hl := Nat.le_of_dvd (by omega : 0<k) hd
    omega
  have filterIntro {Q : ℕ → Prop} {inst : DecidablePred Q} {s : Finset ℕ} {x : ℕ}
      (h : x ∈ s ∧ Q x) : x ∈ @Finset.filter ℕ Q inst s :=
    (@Finset.mem_filter ℕ Q inst s x).mpr h
  have h3 : orderOf (5:ZMod 3) = 2 := by
    change orderOf (5:ZMod 3) = 2
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 2) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl <;> decide
  have h7 : orderOf (5:ZMod 7) = 6 := by
    change orderOf (5:ZMod 7) = 6
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 6) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h17 : orderOf (5:ZMod 17) = 16 := by
    change orderOf (5:ZMod 17) = 16
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 16) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h23 : orderOf (5:ZMod 23) = 22 := by
    change orderOf (5:ZMod 23) = 22
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 22) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h37 : orderOf (5:ZMod 37) = 36 := by
    change orderOf (5:ZMod 37) = 36
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 36) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h43 : orderOf (5:ZMod 43) = 42 := by
    change orderOf (5:ZMod 43) = 42
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 42) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h47 : orderOf (5:ZMod 47) = 46 := by
    change orderOf (5:ZMod 47) = 46
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 46) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h53 : orderOf (5:ZMod 53) = 52 := by
    change orderOf (5:ZMod 53) = 52
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 52) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h73 : orderOf (5:ZMod 73) = 72 := by
    change orderOf (5:ZMod 73) = 72
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 72) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  have h83 : orderOf (5:ZMod 83) = 82 := by
    change orderOf (5:ZMod 83) = 82
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 82) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h97 : orderOf (5:ZMod 97) = 96 := by
    change orderOf (5:ZMod 97) = 96
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 96) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h103 : orderOf (5:ZMod 103) = 102 := by
    change orderOf (5:ZMod 103) = 102
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 102) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h107 : orderOf (5:ZMod 107) = 106 := by
    change orderOf (5:ZMod 107) = 106
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 106) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h113 : orderOf (5:ZMod 113) = 112 := by
    change orderOf (5:ZMod 113) = 112
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 112) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  have h137 : orderOf (5:ZMod 137) = 136 := by
    change orderOf (5:ZMod 137) = 136
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 136) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h157 : orderOf (5:ZMod 157) = 156 := by
    change orderOf (5:ZMod 157) = 156
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 156) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h167 : orderOf (5:ZMod 167) = 166 := by
    change orderOf (5:ZMod 167) = 166
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 166) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h173 : orderOf (5:ZMod 173) = 172 := by
    change orderOf (5:ZMod 173) = 172
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 172) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h193 : orderOf (5:ZMod 193) = 192 := by
    change orderOf (5:ZMod 193) = 192
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 192) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h197 : orderOf (5:ZMod 197) = 196 := by
    change orderOf (5:ZMod 197) = 196
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 196) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  let S : Finset ℕ := {3, 7, 17, 23, 37, 43, 47, 53, 73, 83, 97, 103, 107, 113, 137, 157, 167, 173, 193, 197}
  have hS : S ⊆ (Finset.Icc 3 200).filter (fun p => Nat.Prime p ∧ p ≠ 5 ∧ ∀ k ∈ Finset.Icc 1 (p-2), 5^k % p ≠ 1) := by
    intro p hp
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 3 5 (show orderOf (5:ZMod 3) = 3-1 from h3)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 7 5 (show orderOf (5:ZMod 7) = 7-1 from h7)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 17 5 (show orderOf (5:ZMod 17) = 17-1 from h17)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 23 5 (show orderOf (5:ZMod 23) = 23-1 from h23)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 37 5 (show orderOf (5:ZMod 37) = 37-1 from h37)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 43 5 (show orderOf (5:ZMod 43) = 43-1 from h43)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 47 5 (show orderOf (5:ZMod 47) = 47-1 from h47)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 53 5 (show orderOf (5:ZMod 53) = 53-1 from h53)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 73 5 (show orderOf (5:ZMod 73) = 73-1 from h73)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 83 5 (show orderOf (5:ZMod 83) = 83-1 from h83)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 97 5 (show orderOf (5:ZMod 97) = 97-1 from h97)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 103 5 (show orderOf (5:ZMod 103) = 103-1 from h103)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 107 5 (show orderOf (5:ZMod 107) = 107-1 from h107)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 113 5 (show orderOf (5:ZMod 113) = 113-1 from h113)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 137 5 (show orderOf (5:ZMod 137) = 137-1 from h137)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 157 5 (show orderOf (5:ZMod 157) = 157-1 from h157)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 167 5 (show orderOf (5:ZMod 167) = 167-1 from h167)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 173 5 (show orderOf (5:ZMod 173) = 173-1 from h173)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 193 5 (show orderOf (5:ZMod 193) = 193-1 from h193)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,by decide, noPow 197 5 (show orderOf (5:ZMod 197) = 197-1 from h197)⟩
  have h := Finset.card_le_card hS
  rw [show S.card = 20 by decide] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
