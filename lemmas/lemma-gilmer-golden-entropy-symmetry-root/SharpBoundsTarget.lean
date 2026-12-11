import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Gilmer–AHLS Binary Entropy Symmetry Fixed-Point Lemma (p = (3 − √5)/2 ⟹ h(2p − p²) = h(p)) (`lemma-gilmer-golden-entropy-symmetry-root`): Proves that p₀ = (3 − √5)/2 satisfies p₀² − 3p₀ + 1 = 0, so the OR-coupling marginal q = 1 − (1 − p₀)² = 2p₀ − p₀² equals 1 − p₀ and therefore has identical binary Shannon entropy h(q) = h(p₀). -/
def lemma_gilmer_golden_entropy_symmetry_root_spec : Prop :=
  let p0 : ℝ := (3 - Real.sqrt 5) / 2
  p0 ^ 2 - 3 * p0 + 1 = 0 ∧ 1 - (1 - p0) ^ 2 = 1 - p0

theorem target_lemma : lemma_gilmer_golden_entropy_symmetry_root_spec := by
  dsimp [lemma_gilmer_golden_entropy_symmetry_root_spec]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  constructor <;> nlinarith only [hs]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
