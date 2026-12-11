import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-selberg-lambda2-core/ -/



namespace CrowdSharp.Lemmas

/-- Selberg Λ² upper-bound sieve pointwise majorant for any real weights with λ₁ = 1. -/
def selberg_lambda2_core_spec : Prop :=
  ∀ (P : ℕ) (lam : ℕ → ℝ) (A : Finset ℕ),
    lam 1 = 1 →
    ((A.filter (fun n => Nat.Coprime n P)).card : ℝ) ≤
      ∑ n ∈ A, (∑ d ∈ (Nat.gcd n P).divisors, lam d) ^ 2

theorem target_lemma : selberg_lambda2_core_spec := by
  classical
  intro P lam A hlam
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro n _
  by_cases h : n.Coprime P
  · have hg : n.gcd P = 1 := h
    simp only [ite_eq_left h, hg, Nat.divisors_one, Finset.sum_singleton, hlam, one_pow,
      Nat.cast_one, le_refl]
  · rw [ite_eq_right h]
    exact sq_nonneg _

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
