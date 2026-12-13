import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Jacobi Maximum Power Transfer Theorem (Load R_L = R_S Maximizes V² R_L / (R_S + R_L)² at V² / (4 R_S) With Exact 50% Transfer Efficiency!)
CrowdSharp Stage 0 structural lemma `lemma-mphys-jacobi-maximum-power-transfer-half-efficiency` feeding `summit-classical-mechanics-optics-circuits`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-jacobi-maximum-power-transfer-half-efficiency`. -/
def lemma_statement : Prop :=
  ∀ rs rl : ℝ, 0 < rs → 0 ≤ rl → rl / (rs + rl) ^ 2 ≤ 1 / (4 * rs) ∧ (rs / (rs + rs) = (1 : ℝ) / 2)

theorem target_lemma : lemma_statement := by
  intro rs rl hs hl
  have hp : 0 < rs + rl := add_pos_of_pos_of_nonneg hs hl
  constructor
  · apply (div_le_div_iff₀ (sq_pos_of_pos hp) (by positivity)).mpr
    nlinarith only [sq_nonneg (rs - rl)]
  · field_simp
    <;> linarith

end SharpBounds

#print axioms SharpBounds.target_lemma
