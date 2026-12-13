import CarmichaelNumbersDag.Specs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum.Prime

namespace CarmichaelNumbersDag.FirstFiveCarmichaelWitnessShard

open Specs

-- The individual factorizations use the Korselt certificate from records #47437 and #47493.
private theorem tripleCertificate (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a.Coprime b) (habc : (a * b).Coprime c) (hcomp : ¬ (a * b * c).Prime)
    (hda : (a - 1) ∣ (a * b * c - 1)) (hdb : (b - 1) ∣ (a * b * c - 1))
    (hdc : (c - 1) ∣ (a * b * c - 1)) :
    ¬ (a * b * c).Prime ∧ Squarefree (a * b * c) ∧
      ∀ p ∈ (a * b * c).primeFactors, (p - 1) ∣ (a * b * c - 1) := by
  refine ⟨hcomp, ?_, ?_⟩
  · exact (Nat.squarefree_mul habc).mpr
      ⟨(Nat.squarefree_mul hab).mpr ⟨ha.squarefree, hb.squarefree⟩, hc.squarefree⟩
  · intro p hp
    have hfac : (a * b * c).primeFactors = {a, b, c} := by
      rw [Nat.primeFactors_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero,
        Nat.primeFactors_mul ha.ne_zero hb.ne_zero]
      ext q
      simp [ha.primeFactors, hb.primeFactors, hc.primeFactors, or_assoc]
    rw [hfac] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption

private theorem data_561 :
    ¬ Nat.Prime 561 ∧ Squarefree 561 ∧
    (∀ p ∈ (561 : ℕ).primeFactors, (p - 1) ∣ (561 - 1)) :=
  tripleCertificate 3 11 17 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem data_1105 :
    ¬ Nat.Prime 1105 ∧ Squarefree 1105 ∧
    (∀ p ∈ (1105 : ℕ).primeFactors, (p - 1) ∣ (1105 - 1)) :=
  tripleCertificate 5 13 17 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem data_1729 :
    ¬ Nat.Prime 1729 ∧ Squarefree 1729 ∧
    (∀ p ∈ (1729 : ℕ).primeFactors, (p - 1) ∣ (1729 - 1)) :=
  tripleCertificate 7 13 19 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem data_2465 :
    ¬ Nat.Prime 2465 ∧ Squarefree 2465 ∧
    (∀ p ∈ (2465 : ℕ).primeFactors, (p - 1) ∣ (2465 - 1)) :=
  tripleCertificate 5 17 29 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem data_2821 :
    ¬ Nat.Prime 2821 ∧ Squarefree 2821 ∧
    (∀ p ∈ (2821 : ℕ).primeFactors, (p - 1) ∣ (2821 - 1)) :=
  tripleCertificate 7 13 31 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem of_certificate {n : ℕ} (h₀ : 4 ≤ n)
    (h : ¬ Nat.Prime n ∧ Squarefree n ∧ ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) :
    IsKorseltCarmichael n :=
  ⟨h₀, h.1, h.2.1, fun p hp => Nat.mod_eq_zero_of_dvd (h.2.2 p hp)⟩

theorem first_five_carmichael_ok : FirstFiveCarmichaelWitnessShardSpec :=
  ⟨of_certificate (by norm_num) data_561, of_certificate (by norm_num) data_1105,
   of_certificate (by norm_num) data_1729, of_certificate (by norm_num) data_2465,
   of_certificate (by norm_num) data_2821⟩

#print axioms first_five_carmichael_ok

end CarmichaelNumbersDag.FirstFiveCarmichaelWitnessShard
