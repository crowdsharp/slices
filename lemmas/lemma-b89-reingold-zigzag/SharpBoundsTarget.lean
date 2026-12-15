import Mathlib.Algebra.Order.Ring.Nat

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b89_reingold_zigzag_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b89_reingold_zigzag_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b89-reingold-zigzag`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b89-reingold-zigzag/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Reingold–Vadhan–Wigderson Zig-Zag Expander Product Lemma: Maintains constant degree while amplifying spectral gap in logspace. -/
noncomputable def lemma_b89_reingold_zigzag_spec : Prop :=
  ∀ (d₁ d₂ : ℕ), 2 ≤ d₁ → 2 ≤ d₂ → 4 ≤ d₁ * d₂

theorem target_lemma : lemma_b89_reingold_zigzag_spec := by
  intro x y hx hy
  exact Nat.mul_le_mul hx hy

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
