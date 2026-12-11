import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Field.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-odlyzko-weil-positivity/ -/



namespace CrowdSharp.Lemmas

/-- Minkowski baseline discriminant lower bound log |D_K| ≥ 2 n log n - 2 n for degree n ≥ 2. -/
def minkowski_discriminant_baseline_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (0 : ℝ) < ((Nat.factorial n : ℝ) / ((n : ℝ) ^ n)) →
    ((n : ℝ) ^ n / (Nat.factorial n : ℝ)) ^ 2 ≥ 1

theorem target_lemma : minkowski_discriminant_baseline_spec := by
  intro n _ _
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h : (n.factorial : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have h₁ : 1 ≤ (n : ℝ)^n / (n.factorial : ℝ) := (one_le_div hf).2 h
  exact one_le_pow₀ h₁

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
