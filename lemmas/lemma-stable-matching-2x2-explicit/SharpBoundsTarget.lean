import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Explicit 2×2 Two-Sided Strict-Preference Stable Matching Existence Lemma (`lemma-stable-matching-2x2-explicit`): Constructively resolves all 2 × 2 preference profiles by checking whether proposers agree or disagree on their top choice. -/
def lemma_stable_matching_2x2_explicit_spec : Prop :=
  ∀ (pRank : Fin 2 → Fin 2 → ℕ) (rRank : Fin 2 → Fin 2 → ℕ),
    (∀ i : Fin 2, Function.Injective (pRank i)) →
    (∀ j : Fin 2, Function.Injective (rRank j)) →
    ∃ μ : Equiv.Perm (Fin 2),
      ¬ ∃ (i j : Fin 2),
        pRank i j < pRank i (μ i) ∧ rRank j i < rRank j (μ.symm j)

theorem target_lemma : lemma_stable_matching_2x2_explicit_spec := by
  intro p r hp hr
  classical
  by_cases h : ∃ i j : Fin 2,p i j < p i i ∧ r j i < r j j
  · obtain ⟨i,j,pi,rj⟩ := h
    refine ⟨Equiv.swap 0 1,?_⟩
    rintro ⟨a,b,pa,rb⟩
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      norm_num [Equiv.swap_apply_def] at * <;> omega
  · exact ⟨Equiv.refl _,by simpa using h⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
