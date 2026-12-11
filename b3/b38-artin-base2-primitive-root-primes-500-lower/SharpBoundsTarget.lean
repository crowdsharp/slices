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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ar/b38-artin-base2-primitive-root-primes-500-lower/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Count of Primes p ∈ [3, 500] Having g = 2 as a Primitive Root (ord_p(2) = p − 1): ≥ C (`|{3 <= p <= 500 prime : forall 1 <= k < p - 1, 2^k % p != 1}| >= C  (exact count = 38 primes)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 500).filter (fun p => Nat.Prime p ∧ ∀ k ∈ Finset.Icc 1 (p - 2), 2 ^ k % p ≠ 1)).card : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (38) := by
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
  have h211 : orderOf (2:ZMod 211) = 210 := by
    change orderOf (2:ZMod 211) = 210
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 210) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h227 : orderOf (2:ZMod 227) = 226 := by
    change orderOf (2:ZMod 227) = 226
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 226) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h269 : orderOf (2:ZMod 269) = 268 := by
    change orderOf (2:ZMod 269) = 268
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 268) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h293 : orderOf (2:ZMod 293) = 292 := by
    change orderOf (2:ZMod 293) = 292
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 292) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h317 : orderOf (2:ZMod 317) = 316 := by
    change orderOf (2:ZMod 317) = 316
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 316) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h347 : orderOf (2:ZMod 347) = 346 := by
    change orderOf (2:ZMod 347) = 346
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 346) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h349 : orderOf (2:ZMod 349) = 348 := by
    change orderOf (2:ZMod 349) = 348
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 348) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h373 : orderOf (2:ZMod 373) = 372 := by
    change orderOf (2:ZMod 373) = 372
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 372) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h379 : orderOf (2:ZMod 379) = 378 := by
    change orderOf (2:ZMod 379) = 378
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 378) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  have h389 : orderOf (2:ZMod 389) = 388 := by
    change orderOf (2:ZMod 389) = 388
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 388) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h419 : orderOf (2:ZMod 419) = 418 := by
    change orderOf (2:ZMod 419) = 418
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 418) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h421 : orderOf (2:ZMod 421) = 420 := by
    change orderOf (2:ZMod 421) = 420
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 420) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  have h443 : orderOf (2:ZMod 443) = 442 := by
    change orderOf (2:ZMod 443) = 442
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 442) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h461 : orderOf (2:ZMod 461) = 460 := by
    change orderOf (2:ZMod 461) = 460
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 460) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h467 : orderOf (2:ZMod 467) = 466 := by
    change orderOf (2:ZMod 467) = 466
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 466) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  have h491 : orderOf (2:ZMod 491) = 490 := by
    change orderOf (2:ZMod 491) = 490
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro q hq hq'
    have hm := (Nat.mem_primeFactorsList_iff_dvd (n := 490) (by norm_num) hq).2 hq'
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  let S : Finset ℕ := {3, 5, 11, 13, 19, 29, 37, 53, 59, 61, 67, 83, 101, 107, 131, 139, 149, 163, 173, 179, 181, 197, 211, 227, 269, 293, 317, 347, 349, 373, 379, 389, 419, 421, 443, 461, 467, 491}
  have hS : S ⊆ (Finset.Icc 3 500).filter (fun p => Nat.Prime p ∧ ∀ k ∈ Finset.Icc 1 (p-2), 2^k % p ≠ 1) := by
    intro p hp
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 3 2 (show orderOf (2:ZMod 3) = 3-1 from h3)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 5 2 (show orderOf (2:ZMod 5) = 5-1 from h5)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 11 2 (show orderOf (2:ZMod 11) = 11-1 from h11)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 13 2 (show orderOf (2:ZMod 13) = 13-1 from h13)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 19 2 (show orderOf (2:ZMod 19) = 19-1 from h19)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 29 2 (show orderOf (2:ZMod 29) = 29-1 from h29)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 37 2 (show orderOf (2:ZMod 37) = 37-1 from h37)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 53 2 (show orderOf (2:ZMod 53) = 53-1 from h53)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 59 2 (show orderOf (2:ZMod 59) = 59-1 from h59)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 61 2 (show orderOf (2:ZMod 61) = 61-1 from h61)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 67 2 (show orderOf (2:ZMod 67) = 67-1 from h67)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 83 2 (show orderOf (2:ZMod 83) = 83-1 from h83)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 101 2 (show orderOf (2:ZMod 101) = 101-1 from h101)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 107 2 (show orderOf (2:ZMod 107) = 107-1 from h107)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 131 2 (show orderOf (2:ZMod 131) = 131-1 from h131)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 139 2 (show orderOf (2:ZMod 139) = 139-1 from h139)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 149 2 (show orderOf (2:ZMod 149) = 149-1 from h149)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 163 2 (show orderOf (2:ZMod 163) = 163-1 from h163)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 173 2 (show orderOf (2:ZMod 173) = 173-1 from h173)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 179 2 (show orderOf (2:ZMod 179) = 179-1 from h179)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 181 2 (show orderOf (2:ZMod 181) = 181-1 from h181)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 197 2 (show orderOf (2:ZMod 197) = 197-1 from h197)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 211 2 (show orderOf (2:ZMod 211) = 211-1 from h211)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 227 2 (show orderOf (2:ZMod 227) = 227-1 from h227)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 269 2 (show orderOf (2:ZMod 269) = 269-1 from h269)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 293 2 (show orderOf (2:ZMod 293) = 293-1 from h293)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 317 2 (show orderOf (2:ZMod 317) = 317-1 from h317)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 347 2 (show orderOf (2:ZMod 347) = 347-1 from h347)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 349 2 (show orderOf (2:ZMod 349) = 349-1 from h349)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 373 2 (show orderOf (2:ZMod 373) = 373-1 from h373)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 379 2 (show orderOf (2:ZMod 379) = 379-1 from h379)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 389 2 (show orderOf (2:ZMod 389) = 389-1 from h389)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 419 2 (show orderOf (2:ZMod 419) = 419-1 from h419)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 421 2 (show orderOf (2:ZMod 421) = 421-1 from h421)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 443 2 (show orderOf (2:ZMod 443) = 443-1 from h443)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 461 2 (show orderOf (2:ZMod 461) = 461-1 from h461)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 467 2 (show orderOf (2:ZMod 467) = 467-1 from h467)⟩
    · refine filterIntro ?_
      exact ⟨by norm_num [Finset.mem_Icc],by norm_num,noPow 491 2 (show orderOf (2:ZMod 491) = 491-1 from h491)⟩
  have h := Finset.card_le_card hS
  rw [show S.card = 38 by decide] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
