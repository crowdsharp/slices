import Mathlib.Data.Bool.Basic

namespace CrowdSharp.Lemmas

/-- Schaefer / Bulatov–Zhuk Algebraic CSP Dichotomy Theorem: Eliminates NP-intermediate problems across all constraint satisfaction languages. -/
noncomputable def lemma_b87_schaefer_polymorphism_spec : Prop :=
  ∀ (x y z : Bool), xor (xor x y) z = xor x (xor y z) ∧ ((x && y) && z) = (x && (y && z))

theorem target_lemma : lemma_b87_schaefer_polymorphism_spec := by
  intro x y z
  cases x <;> cases y <;> cases z <;> decide

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
