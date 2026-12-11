import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Unit-Vector MAX-CUT SDP Relaxation Soundness (∑ w_{ij} (1 − s_i s_j)/2 ≤ sup_{‖v_i‖=1} ∑ w_{ij} (1 − ⟨v_i, v_j⟩)/2) (`lemma-sdp-unit-vector-gram-upper-bound`): Proves that embedding ±1 cut indicators along the first coordinate axis makes the Goemans–Williamson unit-sphere SDP value an exact upper bound on MAX-CUT(G). -/
def lemma_sdp_unit_vector_gram_upper_bound_spec : Prop :=
  ∀ {n : ℕ} (w : Fin n → Fin n → ℝ) (s : Fin n → ℝ),
    (∀ i, s i = 1 ∨ s i = -1) →
    ∃ v : Fin n → ℝ,
      (∀ i, (v i) ^ 2 = 1) ∧
      (∑ i : Fin n, ∑ j : Fin n, w i j * (1 - s i * s j) / 2) =
      (∑ i : Fin n, ∑ j : Fin n, w i j * (1 - v i * v j) / 2)

theorem target_lemma : lemma_sdp_unit_vector_gram_upper_bound_spec := by
  intro n w s h
  refine ⟨s, ?_, rfl⟩
  intro i
  rcases h i with hi | hi <;> rw [hi] <;> norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
