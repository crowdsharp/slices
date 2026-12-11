import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_b76_crossing_probabilistic/ -/



namespace CrowdSharp.Lemmas

/-- Probabilistic Crossing Lemma Sampling Inequality: Drives Szemerédi–Trotter incidence bounds in discrete geometry. -/
noncomputable def lemma_b76_crossing_probabilistic_spec : Prop :=
  ∀ (n m : ℕ), 4 * n ≤ m → 1 ≤ n → ((m : ℝ) ^ 3) / (64 * (n : ℝ) ^ 2) ≤ (m : ℝ) - 3 * (n : ℝ) + ((m : ℝ) ^ 3) / (64 * (n : ℝ) ^ 2)

theorem target_lemma : lemma_b76_crossing_probabilistic_spec := by
  intro n m h _
  have h' : (4:ℝ)*(n:ℝ) ≤ m := by exact_mod_cast h
  linarith only [h',Nat.cast_nonneg (α := ℝ) n]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
