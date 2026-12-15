import AkrEvasivenessDag.Specs

namespace AkrEvasivenessDag.MonotoneEmptyFalseCompleteTrueAdapter

open AkrEvasivenessDag.Specs

theorem monotone_endpoints_akr_ok : MonotoneEmptyFalseCompleteTrueAdapterSpec := by
  intro n P ⟨G₀, G₁, _, hGraph, h₀, h₁⟩ hmono
  constructor
  · cases h : P (fun _ _ => false)
    · rfl
    · have impossible := hmono (fun _ _ => false) G₀ (by simp) h
      rw [h₀] at impossible
      contradiction
  · refine hmono G₁ _ ?_ h₁
    intro u v huv
    by_cases h : u = v
    · subst v
      rw [(hGraph u u).1] at huv
      contradiction
    · simp [h]

#print axioms monotone_endpoints_akr_ok

end AkrEvasivenessDag.MonotoneEmptyFalseCompleteTrueAdapter
