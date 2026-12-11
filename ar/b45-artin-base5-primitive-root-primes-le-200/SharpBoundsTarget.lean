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
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 2) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl <;> decide
  have h7 : orderOf (5:ZMod 7) = 6 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 6) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h17 : orderOf (5:ZMod 17) = 16 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 16) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h23 : orderOf (5:ZMod 23) = 22 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 22) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h37 : orderOf (5:ZMod 37) = 36 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 36) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h43 : orderOf (5:ZMod 43) = 42 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 42) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h47 : orderOf (5:ZMod 47) = 46 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 46) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h53 : orderOf (5:ZMod 53) = 52 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 52) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h73 : orderOf (5:ZMod 73) = 72 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 72) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  have h83 : orderOf (5:ZMod 83) = 82 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 82) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h97 : orderOf (5:ZMod 97) = 96 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 96) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h103 : orderOf (5:ZMod 103) = 102 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 102) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h107 : orderOf (5:ZMod 107) = 106 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 106) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h113 : orderOf (5:ZMod 113) = 112 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 112) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  have h137 : orderOf (5:ZMod 137) = 136 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 136) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h157 : orderOf (5:ZMod 157) = 156 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 156) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h167 : orderOf (5:ZMod 167) = 166 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 166) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h173 : orderOf (5:ZMod 173) = 172 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 172) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h193 : orderOf (5:ZMod 193) = 192 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 192) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h197 : orderOf (5:ZMod 197) = 196 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 196) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have certified (p : ℕ) (hp : p ∈ Finset.Icc 3 200) (prime : p.Prime) (hne : p ≠ 5)
      (h : orderOf (5 : ZMod p) = p-1) :
      p ∈ (Finset.Icc 3 200).filter (fun p => Nat.Prime p ∧ p ≠ 5 ∧ ∀ k ∈ Finset.Icc 1 (p-2), 5^k % p ≠ 1) :=
    filterIntro ⟨hp, prime, hne, noPow p 5 h⟩
  let S : Finset ℕ := {3, 7, 17, 23, 37, 43, 47, 53, 73, 83, 97, 103, 107, 113, 137, 157, 167, 173, 193, 197}
  have hS : S ⊆ (Finset.Icc 3 200).filter (fun p => Nat.Prime p ∧ p ≠ 5 ∧ ∀ k ∈ Finset.Icc 1 (p-2), 5^k % p ≠ 1) := by
    intro p hp
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified 3 (by decide) (by norm_num) (by decide) h3
    · exact certified 7 (by decide) (by norm_num) (by decide) h7
    · exact certified 17 (by decide) (by norm_num) (by decide) h17
    · exact certified 23 (by decide) (by norm_num) (by decide) h23
    · exact certified 37 (by decide) (by norm_num) (by decide) h37
    · exact certified 43 (by decide) (by norm_num) (by decide) h43
    · exact certified 47 (by decide) (by norm_num) (by decide) h47
    · exact certified 53 (by decide) (by norm_num) (by decide) h53
    · exact certified 73 (by decide) (by norm_num) (by decide) h73
    · exact certified 83 (by decide) (by norm_num) (by decide) h83
    · exact certified 97 (by decide) (by norm_num) (by decide) h97
    · exact certified 103 (by decide) (by norm_num) (by decide) h103
    · exact certified 107 (by decide) (by norm_num) (by decide) h107
    · exact certified 113 (by decide) (by norm_num) (by decide) h113
    · exact certified 137 (by decide) (by norm_num) (by decide) h137
    · exact certified 157 (by decide) (by norm_num) (by decide) h157
    · exact certified 167 (by decide) (by norm_num) (by decide) h167
    · exact certified 173 (by decide) (by norm_num) (by decide) h173
    · exact certified 193 (by decide) (by norm_num) (by decide) h193
    · exact certified 197 (by decide) (by norm_num) (by decide) h197
  have h := Finset.card_le_card hS
  rw [show S.card = 20 by decide] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
