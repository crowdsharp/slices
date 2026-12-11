import Mathlib.Data.Fin.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Schur's 2-Color Theorem on {1,…,5} (Every 2-Coloring Forces Monochromatic a + b = c) (`lemma-hindman-schur-2color-5`):
    Proves the finite 2-generator base case of Hindman's theorem: every 2-coloring of {1, 2, 3, 4, 5} yields a monochromatic triple {x, y, x + y}. -/
def lemma_hindman_schur_2color_5_spec : Prop :=
  ∀ (χ : Fin 5 → Bool),
    ∃ a b c : Fin 5, (a.val + 1) + (b.val + 1) = (c.val + 1) ∧ χ a = χ b ∧ χ b = χ c

theorem target_lemma : lemma_hindman_schur_2color_5_spec := by
  intro χ
  by_cases h01 : χ 0 = χ 1
  · exact ⟨0,0,1,by decide,rfl,h01⟩
  by_cases h13 : χ 1 = χ 3
  · exact ⟨1,1,3,by decide,rfl,h13⟩
  have h03 : χ 0 = χ 3 := by
    cases e0 : χ 0 <;> cases e1 : χ 1 <;> cases e3 : χ 3 <;> simp_all
  by_cases h02 : χ 0 = χ 2
  · exact ⟨0,2,3,by decide,h02,h02.symm.trans h03⟩
  have h12 : χ 1 = χ 2 := by
    cases e0 : χ 0 <;> cases e1 : χ 1 <;> cases e2 : χ 2 <;> simp_all
  by_cases h14 : χ 1 = χ 4
  · exact ⟨1,2,4,by decide,h12,h12.symm.trans h14⟩
  have h04 : χ 0 = χ 4 := by
    cases e0 : χ 0 <;> cases e1 : χ 1 <;> cases e4 : χ 4 <;> simp_all
  exact ⟨0,3,4,by decide,h03,h03.symm.trans h04⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
