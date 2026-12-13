import ZetaOneLineDag.Specs
import Mathlib.Tactic.Linarith

namespace ZetaOneLineDag.VinogradovKorobovHighTZetaOneLineGate

theorem high_t_zeta_1line_gate_ok : Specs.VinogradovKorobovHighTZetaOneLineGateSpec := by
  intro hlog compact assemble high
  obtain ⟨C₀, hC₀, hsmall⟩ := assemble hlog compact
  obtain ⟨C₁, hC₁, hbig⟩ := high
  refine ⟨max C₀ C₁, hC₀.trans_le (le_max_left _ _), ?_⟩
  intro t ht
  have hl : 0 ≤ Real.log (Real.log t) := (by norm_num : (0 : ℝ) ≤ 4/5).trans (hlog t ht)
  by_cases hb : t ≤ 1000
  · exact (hsmall t ht hb).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl)
  · exact (hbig t (lt_of_not_ge hb)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hl)

#print axioms high_t_zeta_1line_gate_ok

end ZetaOneLineDag.VinogradovKorobovHighTZetaOneLineGate
