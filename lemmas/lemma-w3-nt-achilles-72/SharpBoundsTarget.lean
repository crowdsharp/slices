/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w3_nt_achilles_72/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Smallest Achilles Number 72 = 2³·3² is Powerful With Radical 6. -/
noncomputable def lemma_w3_nt_achilles_72_spec : Prop :=
  (∀ p ∈ (72 : ℕ).primeFactors, p ^ 2 ∣ 72) ∧ (∏ p ∈ (72 : ℕ).primeFactors, p) = 6

private theorem two_prime_factors {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) : (p ^ a * q ^ b).primeFactors = {p, q} := by
  calc
    _ = ({p} : Finset ℕ) ∪ {q} := by
      rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        Nat.primeFactors_pow _ ha, Nat.primeFactors_pow _ hb, hp.primeFactors, hq.primeFactors]
    _ = _ := by
      ext r
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

theorem target_lemma : lemma_w3_nt_achilles_72_spec := by
  have hs : (72 : ℕ).primeFactors = ({2, 3} : Finset ℕ) :=
    two_prime_factors (p := 2) (q := 3) (a := 3) (b := 2) (by decide) (by decide) (by decide) (by decide)
  unfold lemma_w3_nt_achilles_72_spec
  rw [hs, Finset.prod_pair (by decide)]
  constructor
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  · rfl

#print axioms target_lemma

end CrowdSharp.Lemmas
