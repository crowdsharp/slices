/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-mphys-bost-lafforgue-rapid-decay-inclusion`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-mphys-bost-lafforgue-rapid-decay-inclusion/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic

/-!
# ℓ¹(G) ↪ C*_r(G) Spectral Radius Contraction Bound (r_{C*}(x) ≤ ‖x‖_{C*} ≤ ‖x‖_{ℓ¹})
CrowdSharp Stage 0 structural lemma `lemma-mphys-bost-lafforgue-rapid-decay-inclusion` feeding `summit-bost-assembly-conjecture`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-bost-lafforgue-rapid-decay-inclusion`. -/
def lemma_statement : Prop :=
  ∀ r_spec n_cstar n_l1 : ℝ, 0 ≤ r_spec → r_spec ≤ n_cstar → n_cstar ≤ n_l1 → r_spec ≤ n_l1

theorem target_lemma : lemma_statement := by
  intro r s t _ hrs hst
  exact hrs.trans hst

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
