import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-mphys-planck-rayleigh-jeans-ultraviolet-suppression`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-mphys-planck-rayleigh-jeans-ultraviolet-suppression/ (exclude .lake/) -/



/-!
# Planck Blackbody Denominator Dominates Rayleigh–Jeans Linear Mode Growth (e^x − 1 ≥ x + x²/2 > x For x > 0 ⇒ x/(e^x − 1) < 1 Prevents Ultraviolet Catastrophe!)
CrowdSharp Stage 0 structural lemma `lemma-mphys-planck-rayleigh-jeans-ultraviolet-suppression` feeding `summit-quantum-statistics-planck-fermi`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-planck-rayleigh-jeans-ultraviolet-suppression`. -/
def lemma_statement : Prop :=
  ∀ x ex : ℝ, 0 < x → ex ≥ 1 + x + x ^ 2 / 2 → x / (ex - 1) ≤ 1 / (1 + x / 2) ∧ 1 / (1 + x / 2) < 1

theorem target_lemma : lemma_statement := by
  intro x e hx he
  have hden : 0 < e-1 := by nlinarith only [hx,he,sq_nonneg x]
  have haux : 0 < 1 + x/2 := by linarith only [hx]
  refine ⟨?_, (div_lt_iff₀ haux).2 (by linarith only [hx])⟩
  apply (div_le_div_iff₀ hden haux).2
  nlinarith only [he]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
