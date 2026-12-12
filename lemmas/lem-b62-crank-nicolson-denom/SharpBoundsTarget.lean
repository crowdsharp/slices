import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Crank–Nicolson Left-Half-Plane Contraction Lemma -/
noncomputable def lem_b62_crank_nicolson_denom_spec : Prop :=
  ∀ z : ℝ, z ≤ 0 → |1 + z / 2| ≤ |1 - z / 2|

theorem target_lemma : lem_b62_crank_nicolson_denom_spec := by
  intro z hz
  have h : 0 ≤ 1-z/2 := by linarith only [hz]
  rw [abs_of_nonneg h,abs_le]
  constructor <;> linarith only [hz]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
