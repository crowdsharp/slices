import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Hypercube Ternary Sign-Face Enumeration (|{−1, 0, +1}ᵈ| = 3ᵈ Nonempty Faces of [−1, 1]ᵈ) (`lemma-kalai-hypercube-exact-3d-sign-faces`): Each ternary vector w ∈ {−1, 0, +1}ᵈ exposes a unique nonempty face F_w = ∏_i (if w_i = 0 then [−1, 1] else {w_i}) of [−1, 1]ᵈ, establishing tightness of 3ᵈ. -/
def cubeFace {d : ℕ} (w : Fin d → Fin 3) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | ∀ i : Fin d,
    (w i = 0 → -1 ≤ x i ∧ x i ≤ 1) ∧
    (w i = 1 → x i = 1) ∧
    (w i = 2 → x i = -1)}

def lemma_kalai_hypercube_exact_3d_sign_faces_spec : Prop :=
  ∀ d : ℕ,
    Fintype.card (Fin d → Fin 3) = 3 ^ d ∧
    (∀ w : Fin d → Fin 3, (cubeFace w).Nonempty) ∧
    Function.Injective (@cubeFace d)

private def middle (w : Fin 3) : ℝ := ![0,1,-1] w

private theorem center_mem {d : ℕ} (w : Fin d → Fin 3) : (fun i => middle (w i)) ∈ cubeFace w := by
  intro i
  dsimp only
  generalize w i = t
  fin_cases t <;> norm_num [middle]

private theorem codes_eq (a b : Fin 3)
    (h : (b = 1 → middle a = 1) ∧ (b = 2 → middle a = -1))
    (h' : (a = 1 → middle b = 1) ∧ (a = 2 → middle b = -1)) : a = b := by
  fin_cases a <;> fin_cases b <;> norm_num [middle] at *
theorem target_lemma : lemma_kalai_hypercube_exact_3d_sign_faces_spec := by
  intro d
  refine ⟨by simp, fun w => ⟨_,center_mem w⟩, ?_⟩
  intro w w' he
  have h : (fun i => middle (w i)) ∈ cubeFace w' := he ▸ center_mem w
  have h' : (fun i => middle (w' i)) ∈ cubeFace w := he.symm ▸ center_mem w'
  exact funext (fun i => codes_eq _ _ (h i).2 (h' i).2)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
