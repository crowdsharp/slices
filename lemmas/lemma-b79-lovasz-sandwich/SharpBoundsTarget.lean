import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b79_lovasz_sandwich_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b79_lovasz_sandwich_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b79-lovasz-sandwich`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b79-lovasz-sandwich/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Lovász Theta Sandwich Theorem: Semidefinite upper bound on Shannon capacity and independence number. -/
noncomputable def lemma_b79_lovasz_sandwich_spec : Prop :=
  ∀ (n : ℕ), 3 ≤ n → Real.sqrt (n : ℝ) ≤ ((n : ℝ) + 1) / 2

theorem target_lemma : lemma_b79_lovasz_sandwich_spec := by
  intro n hn
  have hs := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  nlinarith only [hs, sq_nonneg (Real.sqrt (n:ℝ) - 1)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
