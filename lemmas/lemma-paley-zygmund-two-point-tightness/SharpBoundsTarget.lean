import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_paley_zygmund_two_point_tightness/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Paley–Zygmund Exact Equality Witness on Two-Point Mixtures {θ μ, M} (`lemma-paley-zygmund-two-point-tightness`): Verifies exact equality Pr[Z > 0] = (E[Z])² / E[Z²] = q on every scaled Bernoulli distribution Z ∈ {0, M} with Pr[Z = M] = q ∈ (0, 1]. -/
def lemma_paley_zygmund_two_point_tightness_spec : Prop :=
  ∀ (q M : ℝ), 0 < q → q ≤ 1 → 0 < M →
    let μ := q * M + (1 - q) * 0
    let m2 := q * (M ^ 2) + (1 - q) * 0
    (μ ^ 2) / m2 = q

theorem target_lemma : lemma_paley_zygmund_two_point_tightness_spec := by
  intro q M hq _ hM μ m2
  simp only [μ, m2, mul_zero, add_zero]
  field_simp

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
