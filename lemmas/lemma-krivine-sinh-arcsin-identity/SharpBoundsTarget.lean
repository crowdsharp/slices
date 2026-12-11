import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Krivine Hyperbolic Threshold Identity (sinh(ln(1 + √2)) = 1) (`lemma-krivine-sinh-arcsin-identity`): Proves Krivine's normalization equation sinh(ln(1 + √2)) = 1, which selects c₀ = ln(1 + √2) so that unit vectors map to unit vectors in Krivine's tensor-power embedding, yielding π / (2 c₀) = π / (2 ln(1 + √2)). -/
def lemma_krivine_sinh_arcsin_identity_spec : Prop :=
  Real.sinh (Real.log (1 + Real.sqrt 2)) = 1

theorem target_lemma : lemma_krivine_sinh_arcsin_identity_spec := by
  unfold lemma_krivine_sinh_arcsin_identity_spec
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  have hrsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [Real.sinh_log hpos]
  field_simp [hpos.ne']
  nlinarith only [hrsq]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
