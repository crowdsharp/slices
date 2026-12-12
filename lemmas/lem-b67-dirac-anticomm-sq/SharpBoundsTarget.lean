import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NoncommRing


namespace CrowdSharp.Lemmas

/-- Clifford Anticommutator Expansion: (A + B)² = A² + AB + BA + B² -/
noncomputable def lem_b67_dirac_anticomm_sq_spec : Prop :=
  ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B + B * A = 0 → (A + B) * (A + B) = A * A + B * B

theorem target_lemma : lem_b67_dirac_anticomm_sq_spec := by
  intro A B h
  calc
    _ = A*A+(A*B+B*A)+B*B := by noncomm_ring
    _ = _ := by rw [h,add_zero]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
