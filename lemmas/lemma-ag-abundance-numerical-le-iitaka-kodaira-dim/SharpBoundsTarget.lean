/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ag-abundance-numerical-le-iitaka-kodaira-dim`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ag-abundance-numerical-le-iitaka-kodaira-dim/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Kawamata Numerical vs. Kodaira Dimension Inequality (0 ≤ κ(X) ≤ ν(X) ≤ dim X; Abundance Asserts κ(X) = ν(X))
CrowdSharp Stage 0 structural lemma `lemma-ag-abundance-numerical-le-iitaka-kodaira-dim` feeding `summit-abundance-conjecture-birational`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-abundance-numerical-le-iitaka-kodaira-dim`. -/
def lemma_statement : Prop :=
  ∀ kap nu n : ℝ, 0 ≤ kap → kap ≤ nu → nu ≤ n → 0 ≤ nu - kap ∧ kap ≤ n

theorem target_lemma : lemma_statement := by
  intro k v n _ h1 h2
  exact ⟨sub_nonneg.mpr h1, h1.trans h2⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
