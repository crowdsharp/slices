/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_schur_gram_hadamard_sum_of_squares_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_schur_gram_hadamard_sum_of_squares_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-schur-gram-hadamard-sum-of-squares`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-schur-gram-hadamard-sum-of-squares/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Schur Gram-Matrix Hadamard Sum-of-Squares Identity (x^T ((U^T U) ∘ (V^T V)) x = ∑_{p,q} (∑_i x_i U_{pi} V_{qi})²) (`lemma-schur-gram-hadamard-sum-of-squares`): Proves Schur's exact sum-of-squares algebraic identity for the quadratic form of the Hadamard product of two Gram matrices. -/
def lemma_schur_gram_hadamard_sum_of_squares_spec : Prop :=
  ∀ {n r s : ℕ} (U : Fin r → Fin n → ℝ) (V : Fin s → Fin n → ℝ) (x : Fin n → ℝ),
    (∑ i : Fin n, ∑ j : Fin n,
      x i * x j * ((∑ p : Fin r, U p i * U p j) * (∑ q : Fin s, V q i * V q j))) =
    (∑ p : Fin r, ∑ q : Fin s, (∑ i : Fin n, x i * U p i * V q i) ^ 2)

private theorem gram_entrywise_squares {n r s : ℕ}
    (U : Fin r → Fin n → ℝ) (V : Fin s → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
      x i*x j*((∑ p : Fin r, U p i*U p j)*(∑ q : Fin s, V q i*V q j))) =
    ∑ p : Fin r, ∑ q : Fin s, (∑ i : Fin n, x i*U p i*V q i)^2 := by
  let t (i j : Fin n) (p : Fin r) (q : Fin s) :=
    (x i*U p i*V q i)*(x j*U p j*V q j)
  have h1 (i j : Fin n) :
      x i*x j*((∑ p : Fin r, U p i*U p j)*(∑ q : Fin s, V q i*V q j)) =
        ∑ p : Fin r, ∑ q : Fin s, t i j p q := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => by dsimp [t]; ring)
  have h2 (p : Fin r) (q : Fin s) :
      (∑ i : Fin n, ∑ j : Fin n, t i j p q) = (∑ i, x i*U p i*V q i)^2 := by
    rw [pow_two, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum ..).symm)
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin r, ∑ q : Fin s, t i j p q := by
      simp only [h1]
    _ = ∑ i : Fin n, ∑ p : Fin r, ∑ j : Fin n, ∑ q : Fin s, t i j p q :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ p : Fin r, ∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin s, t i j p q := Finset.sum_comm
    _ = ∑ p : Fin r, ∑ i : Fin n, ∑ q : Fin s, ∑ j : Fin n, t i j p q :=
      Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
    _ = ∑ p : Fin r, ∑ q : Fin s, ∑ i : Fin n, ∑ j : Fin n, t i j p q :=
      Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
    _ = _ := by simp only [h2]

theorem target_lemma : lemma_schur_gram_hadamard_sum_of_squares_spec := by
  exact @gram_entrywise_squares

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
