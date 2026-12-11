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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fa/b38-factorial-minus1-primes-count-n15-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Count of Factorial Primes n! − 1 Across 3 ≤ n ≤ 15: ≥ C (`|{3 <= n <= 15 : n! - 1 is prime}| >= C  (exact count = 6: n in {3, 4, 6, 7, 12, 14})`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 15).filter (fun n => Nat.Prime (Nat.factorial n - 1))).card : ℕ) : ℝ)

set_option maxRecDepth 4096

private theorem prime5 : Nat.Prime 5 := by norm_num

private theorem prime23 : Nat.Prime 23 := by norm_num

private theorem prime719 : Nat.Prime 719 := by norm_num

private theorem prime5039 : Nat.Prime 5039 := by norm_num

private theorem prime2 : Nat.Prime 2 := by norm_num

private theorem prime53 : Nat.Prime 53 := by norm_num

private theorem prime3 : Nat.Prime 3 := by norm_num

private theorem prime67 : Nat.Prime 67 := by norm_num

private theorem prime1249 : Nat.Prime 1249 := by norm_num

private theorem prime4518883 : Nat.Prime 4518883 := by
  refine PrimeFactorCertificate.certify 4518883 2 [2, 3, 3, 3, 67, 1249] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime67
    · exact prime1249
  · change (2 : ZMod 4518883) ^ 4518882 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 4518883) ^ 2259441 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 4518883) ^ 1506294 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 4518883) ^ 1506294 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 4518883) ^ 1506294 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 4518883) ^ 67446 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 4518883) ^ 3618 ≠ 1
      reduce_mod_char
      decide

private theorem prime479001599 : Nat.Prime 479001599 := by
  refine PrimeFactorCertificate.certify 479001599 13 [2, 53, 4518883] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime53
    · exact prime4518883
  · change (13 : ZMod 479001599) ^ 479001598 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (13 : ZMod 479001599) ^ 239500799 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 479001599) ^ 9037766 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 479001599) ^ 106 ≠ 1
      reduce_mod_char
      decide

private theorem prime101 : Nat.Prime 101 := by norm_num

private theorem prime97 : Nat.Prime 97 := by norm_num

private theorem prime347 : Nat.Prime 347 := by norm_num

private theorem prime2137 : Nat.Prime 2137 := by norm_num

private theorem prime431575699 : Nat.Prime 431575699 := by
  refine PrimeFactorCertificate.certify 431575699 10 [2, 3, 97, 347, 2137] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime97
    · exact prime347
    · exact prime2137
  · change (10 : ZMod 431575699) ^ 431575698 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (10 : ZMod 431575699) ^ 215787849 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 431575699) ^ 143858566 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 431575699) ^ 4449234 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 431575699) ^ 1243734 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 431575699) ^ 201954 ≠ 1
      reduce_mod_char
      decide

private theorem prime87178291199 : Nat.Prime 87178291199 := by
  refine PrimeFactorCertificate.certify 87178291199 17 [2, 101, 431575699] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime101
    · exact prime431575699
  · change (17 : ZMod 87178291199) ^ 87178291198 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (17 : ZMod 87178291199) ^ 43589145599 ≠ 1
      reduce_mod_char
      decide
    · change (17 : ZMod 87178291199) ^ 863151398 ≠ 1
      reduce_mod_char
      decide
    · change (17 : ZMod 87178291199) ^ 202 ≠ 1
      reduce_mod_char
      decide

theorem target_bound : target_pred (6) := by
  let hits : Finset ℕ := {3, 4, 6, 7, 12, 14}
  have hs : hits ⊆ (Finset.Icc 3 15).filter (fun n => Nat.Prime (Nat.factorial n - 1)) := by
    intro n hn
    simp only [hits, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨by decide, prime5⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime23⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime719⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime5039⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime479001599⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime87178291199⟩
  have hc : hits.card = 6 := by decide
  have hn := Finset.card_le_card hs
  rw [hc] at hn
  unfold target_pred
  exact_mod_cast hn

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
