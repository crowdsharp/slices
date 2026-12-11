import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Chebyshev Supremum Norm ℓ_∞^d Exponential Equilateral Witness (e(ℓ_∞^d) = 2^d ≥ d + 1) (`lemma-linf-hypercube-2d-equilateral-witness`): Every pair of distinct binary vectors x ≠ y ∈ {0, 1}^d differs by 1 in at least one coordinate and by ≤ 1 in all coordinates, certifying 2^d pairwise unit-distance points in (ℝ^d, ‖·‖_∞)! -/
def lemma_linf_hypercube_2d_equilateral_witness_spec : Prop :=
  ∀ (d : ℕ) (x y : Fin d → Bool),
    1 ≤ d → x ≠ y →
    (∃ k : Fin d, |(if x k then (1 : ℝ) else 0) - (if y k then 1 else 0)| = 1) ∧
    (∀ k : Fin d, |(if x k then (1 : ℝ) else 0) - (if y k then 1 else 0)| ≤ 1)

theorem target_lemma : lemma_linf_hypercube_2d_equilateral_witness_spec := by
  intro d x y hd hxy
  obtain ⟨k,hk⟩ : ∃ k, x k ≠ y k := by by_contra! he; exact hxy (funext he)
  constructor
  · refine ⟨k,?_⟩
    cases e : x k <;> cases f : y k <;> first | exact False.elim (hk (e.trans f.symm)) | norm_num
  · intro j
    cases x j <;> cases y j <;> norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
