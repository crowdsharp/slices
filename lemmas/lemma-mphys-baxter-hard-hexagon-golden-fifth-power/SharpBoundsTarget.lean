import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Baxter Hard-Hexagon Critical Fugacity Fifth-Power Golden Identity (If φ² = φ + 1 Then φ⁵ = 5φ + 3, Satisfying φ⁵ − 11 = 5φ − 8 and (φ⁵)² − 11 φ⁵ − 1 = 0!)
CrowdSharp Stage 0 structural lemma `lemma-mphys-baxter-hard-hexagon-golden-fifth-power` feeding `summit-quantum-field-theory-stat-mech-sle-criticality-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-baxter-hard-hexagon-golden-fifth-power`. -/
def lemma_statement : Prop :=
  ∀ phi : ℝ, phi ^ 2 = phi + 1 → (phi ^ 5 = 5 * phi + 3) ∧ ((phi ^ 5) ^ 2 - 11 * (phi ^ 5) - 1 = 0)

theorem target_lemma : lemma_statement := by
  intro x hx
  have h3 : x^3 = 2*x+1 := by linear_combination (x+1)*hx
  have h4 : x^4 = 3*x+2 := by linear_combination (x^2+x+2)*hx
  have h5 : x^5 = 5*x+3 := by linear_combination (x^3+x^2+2*x+3)*hx
  refine ⟨h5,?_⟩
  rw [h5]
  nlinarith only [hx]

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
