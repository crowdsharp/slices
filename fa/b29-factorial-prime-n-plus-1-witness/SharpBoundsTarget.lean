import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/- @donor: lucas-prime-factor-list-certificate | Certifies primality from a list of prime factors of p-1 and modular powers. -/
namespace PrimeFactorCertificate

private theorem prime_dvd_prod_mem {q : ℕ} (hq : Nat.Prime q) (ps : List ℕ)
    (hps : ∀ p ∈ ps, Nat.Prime p) (hd : q ∣ ps.prod) : q ∈ ps := by
  induction ps with
  | nil =>
    have hone : q ∣ 1 := by simpa only [List.prod_nil] using hd
    exact (hq.ne_one (Nat.dvd_one.mp hone)).elim
  | cons p ps ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hp | htail
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (hps p List.mem_cons_self)).mp hp
      exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons_of_mem p (ih (fun a ha => hps a (List.mem_cons_of_mem p ha)) htail)

/-- Apply Lucas primality without evaluating Mathlib's factorization of p-1. -/
theorem certify (p b : ℕ) (ps : List ℕ) (hprod : ps.prod = p - 1)
    (hprimes : ∀ q ∈ ps, Nat.Prime q) (hpow : (b : ZMod p) ^ (p - 1) = 1)
    (hproper : ∀ q ∈ ps, (b : ZMod p) ^ ((p - 1) / q) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p (b : ZMod p) hpow
  intro q hq hd
  apply hproper q (prime_dvd_prod_mem hq ps hprimes ?_)
  exact hprod.symm ▸ hd

example : Nat.Prime 17 := by
  refine certify 17 3 [2, 2, 2, 2] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hq
    exact hq.symm ▸ Nat.prime_two
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hq
    subst q
    decide

end PrimeFactorCertificate
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fa/b29-factorial-prime-n-plus-1-witness/ (exclude .lake/) -/


namespace SharpBounds

/-- Largest Lean-certified index `n ≥ C` for which `n! + 1` or `n! - 1` is prime (`n = 11` certifies `11! + 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ C ≤ (n : ℝ) ∧ (Nat.Prime (Nat.factorial n + 1) ∨ Nat.Prime (Nat.factorial n - 1))

private theorem prime39916801 : Nat.Prime 39916801 := by
  refine PrimeFactorCertificate.certify 39916801 26 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 11] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · change (26 : ZMod 39916801) ^ 39916800 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (26 : ZMod 39916801) ^ 19958400 ≠ 1
      reduce_mod_char
      decide
    · change (26 : ZMod 39916801) ^ 19958400 ≠ 1
      reduce_mod_char
      decide
    · change (26 : ZMod 39916801) ^ 19958400 ≠ 1
      reduce_mod_char
      decide
    · change (26 : ZMod 39916801) ^ 19958400 ≠ 1
      reduce_mod_char
      decide
    · change (26 : ZMod 39916801) ^ 19958400 ≠ 1
      reduce_mod_char
      decide
    · change (26 : ZMod 39916801) ^ 19958400 ≠ 1
      reduce_mod_char
      decide
    · change (26 : ZMod 39916801) ^ 19958400 ≠ 1
      reduce_mod_char
      decide
    · change (26 : ZMod 39916801) ^ 19958400 ≠ 1
      reduce_mod_char
      decide
    · change (26 : ZMod 39916801) ^ 13305600 ≠ 1
      reduce_mod_char
      decide
    · change (26 : ZMod 39916801) ^ 13305600 ≠ 1
      reduce_mod_char
      decide
    · change (26 : ZMod 39916801) ^ 13305600 ≠ 1
      reduce_mod_char
      decide
    · change (26 : ZMod 39916801) ^ 13305600 ≠ 1
      reduce_mod_char
      decide
    · change (26 : ZMod 39916801) ^ 7983360 ≠ 1
      reduce_mod_char
      decide
    · change (26 : ZMod 39916801) ^ 7983360 ≠ 1
      reduce_mod_char
      decide
    · change (26 : ZMod 39916801) ^ 5702400 ≠ 1
      reduce_mod_char
      decide
    · change (26 : ZMod 39916801) ^ 3628800 ≠ 1
      reduce_mod_char
      decide

theorem target_bound : target_pred (11) := by
  refine ⟨11, by decide, by norm_num, Or.inl ?_⟩
  exact prime39916801

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
