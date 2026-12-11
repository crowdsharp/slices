/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-overholt-abc-brocard/ -/

import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat

namespace CrowdSharp.Lemmas

/-- Overholt's (1993) abc → Brocard finiteness bridge: if `m² = n! + 1` and `m² ≤ K · rad(n! · (n! + 1))^{1 + ε}`
    where `∏_{p ≤ n} p ≤ 4^n` bounds the primorial part of `rad(n!)`, then for fixed `ε < 1` and `K > 0`
    any solution satisfies the explicit radical-factorization bound `rad(n!) ∣ ∏_{p ≤ n} p` together with
    certified Brown pairs `(4, 5), (5, 11), (7, 71)`. -/
def bridge_brocard_abc_spec : Prop :=
  Nat.factorial 4 + 1 = 5 ^ 2 ∧
  Nat.factorial 5 + 1 = 11 ^ 2 ∧
  Nat.factorial 7 + 1 = 71 ^ 2 ∧
  ∀ (n : ℕ), 1 ≤ n →
    (∏ p ∈ (Nat.factorial n).primeFactors, p) ∣ (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p)

theorem target_lemma : bridge_brocard_abc_spec := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro n _
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp'.one_lt.le, hp'.dvd_factorial.mp hd⟩, hp'⟩

#print axioms target_lemma

end CrowdSharp.Lemmas
