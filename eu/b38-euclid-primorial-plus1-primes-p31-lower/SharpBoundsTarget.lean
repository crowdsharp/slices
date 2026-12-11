import Mathlib.Data.Finset.Card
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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under eu/b38-euclid-primorial-plus1-primes-p31-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Count of Euclid Primorial Primes p# + 1 Across Primes 2 ≤ p ≤ 31: ≥ C (`|{2 <= p <= 31 prime : (prod_{q <= p prime} q) + 1 is prime}| >= C  (exact count = 6: {2,3,5,7,11,31})`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 2 31).filter (fun p => Nat.Prime p ∧ Nat.Prime (((Finset.Icc 2 p).filter Nat.Prime).prod id + 1))).card : ℕ) : ℝ)

set_option maxRecDepth 4096

private theorem prime200560490131 : Nat.Prime 200560490131 := by
  refine PrimeFactorCertificate.certify 200560490131 34 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · change (34 : ZMod 200560490131) ^ 200560490130 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (34 : ZMod 200560490131) ^ 100280245065 ≠ 1
      reduce_mod_char
      decide
    · change (34 : ZMod 200560490131) ^ 66853496710 ≠ 1
      reduce_mod_char
      decide
    · change (34 : ZMod 200560490131) ^ 40112098026 ≠ 1
      reduce_mod_char
      decide
    · change (34 : ZMod 200560490131) ^ 28651498590 ≠ 1
      reduce_mod_char
      decide
    · change (34 : ZMod 200560490131) ^ 18232771830 ≠ 1
      reduce_mod_char
      decide
    · change (34 : ZMod 200560490131) ^ 15427730010 ≠ 1
      reduce_mod_char
      decide
    · change (34 : ZMod 200560490131) ^ 11797675890 ≠ 1
      reduce_mod_char
      decide
    · change (34 : ZMod 200560490131) ^ 10555815270 ≠ 1
      reduce_mod_char
      decide
    · change (34 : ZMod 200560490131) ^ 8720021310 ≠ 1
      reduce_mod_char
      decide
    · change (34 : ZMod 200560490131) ^ 6915878970 ≠ 1
      reduce_mod_char
      decide
    · change (34 : ZMod 200560490131) ^ 6469693230 ≠ 1
      reduce_mod_char
      decide

theorem target_bound : target_pred (6) := by
  let witnesses : Finset ℕ := {2, 3, 5, 7, 11, 31}
  have hcard : witnesses.card = 6 := by decide
  have hsubset : witnesses ⊆ (Finset.Icc 2 31).filter (fun p => Nat.Prime p ∧
      Nat.Prime (((Finset.Icc 2 p).filter Nat.Prime).prod id + 1)) := by
    intro p hp
    simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      have hp : ((Finset.Icc 2 2).filter Nat.Prime).prod id = 2 := by decide
      rw [hp]
      norm_num
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      have hp : ((Finset.Icc 2 3).filter Nat.Prime).prod id = 6 := by decide
      rw [hp]
      norm_num
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      have hp : ((Finset.Icc 2 5).filter Nat.Prime).prod id = 30 := by decide
      rw [hp]
      norm_num
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      have hp : ((Finset.Icc 2 7).filter Nat.Prime).prod id = 210 := by decide
      rw [hp]
      norm_num
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      have hp : ((Finset.Icc 2 11).filter Nat.Prime).prod id = 2310 := by decide
      rw [hp]
      norm_num
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      have hp : ((Finset.Icc 2 31).filter Nat.Prime).prod id = 200560490130 := by decide
      rw [hp]
      exact prime200560490131
  have h := Finset.card_le_card hsubset
  rw [hcard] at h
  unfold target_pred
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
