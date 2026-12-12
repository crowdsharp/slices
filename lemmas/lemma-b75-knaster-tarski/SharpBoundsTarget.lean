import Mathlib.Order.FixedPoints
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset


namespace CrowdSharp.Lemmas

/-- Knaster–Tarski Complete Lattice Fixed-Point Theorem: Foundational fixed-point lemma in order theory and program semantics. -/
noncomputable def lemma_b75_knaster_tarski_spec : Prop :=
  ∀ (n : ℕ) (f : Finset (Fin n) → Finset (Fin n)), Monotone f → ∃ S : Finset (Fin n), f S = S ∧ ∀ T : Finset (Fin n), f T ⊆ T → S ⊆ T

theorem target_lemma : lemma_b75_knaster_tarski_spec := by
  intro n f hf
  classical
  let enumeration (X : Set (Fin n)) := Finset.univ.filter (fun i => i ∈ X)
  have hm (X : Set (Fin n)) (i : Fin n) : i ∈ enumeration X ↔ i ∈ X := by simp [enumeration]
  let F : Set (Fin n) →o Set (Fin n) := ⟨fun X => (f (enumeration X) : Set (Fin n)),by
    intro X Y h
    exact hf fun i hi => (hm Y i).2 (h ((hm X i).1 hi))⟩
  let S := enumeration F.lfp
  have hs : (f S : Set (Fin n)) = F.lfp := F.map_lfp
  refine ⟨S,Finset.coe_injective ?_,?_⟩
  · rw [hs]
    exact Set.ext fun i => (hm F.lfp i).symm
  · intro T hT i hi
    have hET : enumeration (T : Set (Fin n)) = T := Finset.ext (hm T)
    have hFT : F (T : Set (Fin n)) ≤ (T : Set (Fin n)) := by
      change (f (enumeration (T : Set (Fin n))) : Set (Fin n)) ⊆ T
      rw [hET]
      exact hT
    exact F.lfp_le hFT ((hm F.lfp i).1 hi)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
