import CerecedaRecoloringDag.Specs

open scoped Classical

namespace CerecedaRecoloringDag.RecoloringWalkTransitivityAdapter


theorem recolor_walk_concat_ok : CerecedaRecoloringDag.Specs.RecoloringWalkTransitivityAdapterSpec := by
  intro n k L₁ L₂ adj α γ β s₁ s₂ hα hγ hγ' hβ h₁ hstep₁ h₂ hstep₂
  let seq (t : ℕ) := if t < L₁ then s₁ t else s₂ (t-L₁)
  have before (t : ℕ) (ht : t < L₁) : seq t = s₁ t := by simp [seq,ht]
  have after (t : ℕ) (ht : L₁ ≤ t) : seq t = s₂ (t-L₁) := by simp [seq,show ¬ t < L₁ by omega]
  have seam : seq L₁ = s₁ L₁ := by rw [after L₁ (by omega), Nat.sub_self,hγ',hγ]
  refine ⟨seq,?_,?_,?_,?_⟩
  · by_cases he : L₁ = 0
    · simpa [he] using seam.trans (show s₁ L₁ = α by simpa [he] using hα)
    · exact (before 0 (by omega)).trans hα
  · rw [after _ (by omega), show L₁+L₂-L₁ = L₂ by omega,hβ]
  · intro t ht u v e
    by_cases hb : t < L₁
    · rw [before _ hb]
      exact h₁ t (by omega) u v e
    · rw [after _ (by omega)]
      exact h₂ (t-L₁) (by omega) u v e
  · intro t ht
    by_cases hb : t < L₁
    · rw [before _ hb]
      by_cases hc : t + 1 < L₁
      · rw [before _ hc]
        exact hstep₁ t hb
      · rw [show t + 1 = L₁ by omega, seam, show L₁ = t+1 by omega]
        exact hstep₁ t hb
    · rw [after t (by omega), after (t+1) (by omega), show t+1-L₁ = (t-L₁)+1 by omega]
      exact hstep₂ (t-L₁) (by omega)

end CerecedaRecoloringDag.RecoloringWalkTransitivityAdapter
