import RyserHypergraphDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

open scoped Classical

namespace RyserHypergraphDag.MaximalMatchingRFactorWitness


theorem maximal_matching_rfactor_ryser_ok : RyserHypergraphDag.Specs.MaximalMatchingRFactorWitnessSpec := by
  classical
  intro r m E edge ν _ _ hbound
  let matching (S : Finset (Fin E)) : Prop :=
    ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → ∀ p : Fin r, edge e₁ p ≠ edge e₂ p
  let candidates := (Finset.univ : Finset (Fin E)).powerset.filter matching
  have memCandidates (S : Finset (Fin E)) : S ∈ candidates ↔ matching S := by
    simp [candidates]
  have nonempty : candidates.Nonempty := ⟨∅, (memCandidates ∅).mpr (by simp [matching])⟩
  obtain ⟨S, hS, hmax⟩ := candidates.exists_max_image Finset.card nonempty
  have hmatching := (memCandidates S).mp hS
  let T (p : Fin r) := S.image (fun e => edge e p)
  refine ⟨T, ?_, ?_⟩
  · calc
      ∑ p : Fin r, (T p).card ≤ ∑ _p : Fin r, ν :=
        Finset.sum_le_sum fun p _ => Finset.card_image_le.trans (hbound S hmatching)
      _ = r * ν := by simp
  · intro e
    by_contra! hmiss
    have hnot : e ∉ S := by
      intro he
      let p : Fin r := ⟨0, by omega⟩
      exact hmiss p (Finset.mem_image_of_mem _ he)
    have hdisjoint (e' : Fin E) (he' : e' ∈ S) (p : Fin r) :
        edge e p ≠ edge e' p := by
      intro heq
      apply hmiss p
      rw [heq]
      exact Finset.mem_image_of_mem _ he'
    have hinsert : matching (insert e S) := by
      intro e₁ he₁ e₂ he₂ hne p
      rcases Finset.mem_insert.mp he₁ with heq | hS₁
      · subst e₁
        exact hdisjoint e₂ ((Finset.mem_insert.mp he₂).resolve_left (Ne.symm hne)) p
      · rcases Finset.mem_insert.mp he₂ with heq | hS₂
        · subst e₂
          exact Ne.symm (hdisjoint e₁ hS₁ p)
        · exact hmatching e₁ hS₁ e₂ hS₂ hne p
    have hle := hmax (insert e S) ((memCandidates _).mpr hinsert)
    rw [Finset.card_insert_of_notMem hnot] at hle
    omega

end RyserHypergraphDag.MaximalMatchingRFactorWitness
