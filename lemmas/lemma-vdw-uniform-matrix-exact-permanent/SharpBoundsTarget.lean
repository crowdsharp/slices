/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_vdw_uniform_matrix_exact_permanent/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Uniform Doubly Stochastic Matrix (1/n) J_n Exact Permanent n! / n^n (`lemma-vdw-uniform-matrix-exact-permanent`): Evaluates the permanent of the constant 1/n matrix over Fintype.card (Equiv.Perm (Fin n)) = n! terms, certifying sharpness of Van der Waerden's bound. -/
def lemma_vdw_uniform_matrix_exact_permanent_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∑ _σ : Equiv.Perm (Fin n), ∏ _i : Fin n, ((1 : ℝ) / (n : ℝ))) =
      (Nat.factorial n : ℝ) / ((n : ℝ) ^ n)

private theorem uniform (n : ℕ) :
    (∑ _σ : Equiv.Perm (Fin n), ∏ _i : Fin n, ((1:ℝ)/(n:ℝ))) =
      (Nat.factorial n : ℝ) / ((n : ℝ)^n) := by
  simp [Fintype.card_perm, div_pow, div_eq_mul_inv]

theorem target_lemma : lemma_vdw_uniform_matrix_exact_permanent_spec := by
  intro n _
  exact uniform n

#print axioms target_lemma

end CrowdSharp.Lemmas
