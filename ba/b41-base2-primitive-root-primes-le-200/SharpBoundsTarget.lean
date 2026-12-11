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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ba/b41-base2-primitive-root-primes-le-200/ (exclude .lake/) -/


namespace SharpBounds

/-- Count of Odd Primes 3 ≤ p ≤ 200 Having g = 2 as a Primitive Root (#{2^k mod p} = p − 1, ≥ C) (`|{3 <= p <= 200 prime : |{2^k mod p : 1 <= k <= p - 1}| = p - 1}| >= C  (16 -> sharp 22)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 200).filter (fun p => Nat.Prime p ∧ ((Finset.Icc 1 (p - 1)).image (fun k => (2 ^ k) % p)).card = p - 1)).card : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (22) := by
  unfold target_pred
  have imageCount (p : ℕ) (hp : 2 ≤ p) (h : orderOf (2:ZMod p) = p-1) :
      ((Finset.Icc 1 (p-1)).image (fun k => 2^k % p)).card = p-1 := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro a ha b hb hab
      have he := (ZMod.natCast_eq_natCast_iff' (2^a) (2^b) p).2 hab
      simp only [Nat.cast_pow,Nat.cast_ofNat] at he
      have hf : IsOfFinOrder (2:ZMod p) := isOfFinOrder_iff_pow_eq_one.mpr
        ⟨p-1,by omega,h ▸ pow_orderOf_eq_one _⟩
      have hmod := hf.pow_inj_mod.mp he
      rw [h] at hmod
      obtain ⟨a1,a2⟩ := Finset.mem_Icc.mp ha
      obtain ⟨b1,b2⟩ := Finset.mem_Icc.mp hb
      by_cases ae : a=p-1 <;> by_cases be : b=p-1
      · omega
      · rw [ae, Nat.mod_self, Nat.mod_eq_of_lt (by omega : b < p-1)] at hmod
        omega
      · rw [be, Nat.mod_self, Nat.mod_eq_of_lt (by omega : a < p-1)] at hmod
        omega
      · rwa [Nat.mod_eq_of_lt (by omega : a < p-1),Nat.mod_eq_of_lt (by omega : b < p-1)] at hmod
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
  have h101 : orderOf (2:ZMod 101) = 100 := by
    change orderOf (2:ZMod 101) = 100
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 100) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h107 : orderOf (2:ZMod 107) = 106 := by
    change orderOf (2:ZMod 107) = 106
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 106) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h131 : orderOf (2:ZMod 131) = 130 := by
    change orderOf (2:ZMod 131) = 130
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 130) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h139 : orderOf (2:ZMod 139) = 138 := by
    change orderOf (2:ZMod 139) = 138
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 138) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h149 : orderOf (2:ZMod 149) = 148 := by
    change orderOf (2:ZMod 149) = 148
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 148) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h163 : orderOf (2:ZMod 163) = 162 := by
    change orderOf (2:ZMod 163) = 162
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 162) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  have h173 : orderOf (2:ZMod 173) = 172 := by
    change orderOf (2:ZMod 173) = 172
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 172) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h179 : orderOf (2:ZMod 179) = 178 := by
    change orderOf (2:ZMod 179) = 178
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 178) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h181 : orderOf (2:ZMod 181) = 180 := by
    change orderOf (2:ZMod 181) = 180
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 180) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  have h197 : orderOf (2:ZMod 197) = 196 := by
    change orderOf (2:ZMod 197) = 196
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 196) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  let S : Finset ℕ := {3, 5, 11, 13, 19, 29, 37, 53, 59, 61, 67, 83, 101, 107, 131, 139, 149, 163, 173, 179, 181, 197}
  have hS : S ⊆ (Finset.Icc 3 200).filter (fun p => Nat.Prime p ∧ ((Finset.Icc 1 (p-1)).image (fun k => 2^k % p)).card=p-1) := by
    intro p hp
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 3 (by decide) (show orderOf (2:ZMod 3) = 3-1 from h3)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 5 (by decide) (show orderOf (2:ZMod 5) = 5-1 from h5)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 11 (by decide) (show orderOf (2:ZMod 11) = 11-1 from h11)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 13 (by decide) (show orderOf (2:ZMod 13) = 13-1 from h13)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 19 (by decide) (show orderOf (2:ZMod 19) = 19-1 from h19)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 29 (by decide) (show orderOf (2:ZMod 29) = 29-1 from h29)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 37 (by decide) (show orderOf (2:ZMod 37) = 37-1 from h37)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 53 (by decide) (show orderOf (2:ZMod 53) = 53-1 from h53)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 59 (by decide) (show orderOf (2:ZMod 59) = 59-1 from h59)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 61 (by decide) (show orderOf (2:ZMod 61) = 61-1 from h61)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 67 (by decide) (show orderOf (2:ZMod 67) = 67-1 from h67)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 83 (by decide) (show orderOf (2:ZMod 83) = 83-1 from h83)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 101 (by decide) (show orderOf (2:ZMod 101) = 101-1 from h101)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 107 (by decide) (show orderOf (2:ZMod 107) = 107-1 from h107)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 131 (by decide) (show orderOf (2:ZMod 131) = 131-1 from h131)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 139 (by decide) (show orderOf (2:ZMod 139) = 139-1 from h139)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 149 (by decide) (show orderOf (2:ZMod 149) = 149-1 from h149)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 163 (by decide) (show orderOf (2:ZMod 163) = 163-1 from h163)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 173 (by decide) (show orderOf (2:ZMod 173) = 173-1 from h173)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 179 (by decide) (show orderOf (2:ZMod 179) = 179-1 from h179)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 181 (by decide) (show orderOf (2:ZMod 181) = 181-1 from h181)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,imageCount 197 (by decide) (show orderOf (2:ZMod 197) = 197-1 from h197)⟩
  have h := Finset.card_le_card hS
  rw [show S.card = 22 by decide] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
