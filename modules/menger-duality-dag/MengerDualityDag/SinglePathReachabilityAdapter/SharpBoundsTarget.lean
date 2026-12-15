import MengerDualityDag.Specs
namespace MengerDualityDag.SinglePathReachabilityAdapter
open MengerDualityDag.Specs
theorem single_path_reachability_ok : SinglePathReachabilityAdapterSpec := by
  intro n arc s t hst harc
  constructor
  · refine ⟨fun _ => 0, fun r => Fin.elim0 r, ?_, ?_, ?_⟩
    all_goals intro r; exact Fin.elim0 r
  · intro hseparator
    have reachable : ∃ L : ℕ, ∃ p : Fin (L + 1) → Fin n,
        p 0 = s ∧ p (Fin.last L) = t ∧
        (∀ j : Fin L, arc (p j.castSucc) (p j.succ) = true) := by
      apply Classical.byContradiction
      intro hn
      refine hseparator ⟨∅, by simp, by simp, by simp, ?_⟩
      intro L p hs ht hp
      exact False.elim (hn ⟨L, p, hs, ht, hp⟩)
    obtain ⟨L, p, hs, ht, hp⟩ := reachable
    cases L with
    | zero =>
      exact False.elim (hst (hs.symm.trans ht))
    | succ L =>
      cases L with
      | zero =>
        have edge := hp (0 : Fin 1)
        change arc (p 0) (p (Fin.last 1)) = true at edge
        rw [hs, ht, harc] at edge
        cases edge
      | succ L =>
        exact ⟨fun _ => L + 1, fun _ => p, fun _ => ⟨hs, ht⟩, fun _ => hp,
          fun r₁ r₂ hne => False.elim (hne (Subsingleton.elim r₁ r₂))⟩
#print axioms single_path_reachability_ok
end MengerDualityDag.SinglePathReachabilityAdapter
