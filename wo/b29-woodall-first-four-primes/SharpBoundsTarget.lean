import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wo/b29-woodall-first-four-primes/ (exclude .lake/) -/


namespace SharpBounds

/-- Largest Lean-certified index `n ≥ C` for which the Woodall number `n · 2^n - 1` is prime (`n = 6` gives `383`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ C ≤ (n : ℝ) ∧ Nat.Prime (n * 2 ^ n - 1)

private theorem prime2 : Nat.Prime 2 := by norm_num

private theorem prime7 : Nat.Prime 7 := by norm_num

private theorem prime41057 : Nat.Prime 41057 := by norm_num

private theorem prime56041 : Nat.Prime 56041 := by norm_num

private theorem prime32212254719 : Nat.Prime 32212254719 := by
  refine PrimeFactorCertificate.certify 32212254719 7 [2, 7, 41057, 56041] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime41057
    · exact prime56041
  · change (7 : ZMod 32212254719) ^ 32212254718 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (7 : ZMod 32212254719) ^ 16106127359 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 32212254719) ^ 4601750674 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 32212254719) ^ 784574 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 32212254719) ^ 574798 ≠ 1
      reduce_mod_char
      decide

theorem target_bound : target_pred (30) := by
  exact ⟨30, by decide, by norm_num, prime32212254719⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
