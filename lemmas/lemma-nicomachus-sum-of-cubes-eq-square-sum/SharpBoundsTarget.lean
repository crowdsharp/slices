/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_nicomachus_sum_of_cubes_eq_square_sum_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_nicomachus_sum_of_cubes_eq_square_sum_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-nicomachus-sum-of-cubes-eq-square-sum`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-nicomachus-sum-of-cubes-eq-square-sum/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Nicomachus's Sum-of-Cubes Identity (∑_{k=1}^m k³ = (∑_{k=1}^m k)² for All m ∈ ℕ) (`lemma-nicomachus-sum-of-cubes-eq-square-sum`): Proves Nicomachus's identity — the exact n = p^{m−1} prime-power anchor of Liouville's Divisor-Cube Theorem. -/
def lemma_nicomachus_sum_of_cubes_eq_square_sum_spec : Prop :=
  ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, k ^ 3 = (∑ k ∈ Finset.Icc 1 m, k) ^ 2


private theorem triangular_double (n : ℕ) :
    2 * (∑ i ∈ Finset.Icc 1 n, i) = n * (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.mul_add, ih]
    ring

theorem target_lemma : lemma_nicomachus_sum_of_cubes_eq_square_sum_spec := by
  intro m
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]
    have h := triangular_double n
    nlinarith only [congrArg (fun x : ℕ => x * (n+1)) h]

#print axioms target_lemma

end CrowdSharp.Lemmas
