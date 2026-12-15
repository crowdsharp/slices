import GibbardSatterthwaiteDag.Specs
namespace GibbardSatterthwaiteDag.SingleVoterUnanimityAdapter
open GibbardSatterthwaiteDag.Specs
theorem single_voter_unanimity_ok : SingleVoterUnanimityAdapterSpec := by
  intro m _ f honto hstrategy P a ha
  obtain ⟨Q, hQ⟩ := honto a
  have hprofile : Function.update P (0 : Fin 1) (Q 0) = Q := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  have h := hstrategy P 0 (Q 0)
  rw [hprofile, hQ] at h
  change ¬ (P 0) (f P) < (P 0) a at h
  change (P 0) a < (P 0) (f P)
  exact lt_of_le_of_ne (le_of_not_gt h) (fun hh => ha ((P 0).injective hh))
#print axioms single_voter_unanimity_ok
end GibbardSatterthwaiteDag.SingleVoterUnanimityAdapter
