import LeviHadwigerIlluminationDag.Specs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Data.Fintype.EquivFin

open scoped Classical

namespace LeviHadwigerIlluminationDag.CompactFiniteInteriorTranslateCoverWitness


theorem compact_finite_int_cover_ok : LeviHadwigerIlluminationDag.Specs.CompactFiniteInteriorTranslateCoverWitnessSpec := by
  intro d K _ hK ⟨a,ha⟩
  let U (t : Fin d → ℝ) : Set (Fin d → ℝ) := (fun x => x-t) ⁻¹' interior K
  have hU (t : Fin d → ℝ) : IsOpen (U t) :=
    isOpen_interior.preimage (continuous_id.sub continuous_const)
  have hc : K ⊆ ⋃ t, U t := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x-a, ?_⟩
    change x - (x-a) ∈ interior K
    simpa using ha
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hc
  let e := s.equivFin.symm
  refine ⟨s.card, fun i => (e i).val, ?_⟩
  intro x hx
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hs hx)
  obtain ⟨hts, htx⟩ := Set.mem_iUnion.mp ht
  refine ⟨s.equivFin ⟨t,hts⟩, ?_⟩
  simpa [e, U, Pi.sub_def] using htx

end LeviHadwigerIlluminationDag.CompactFiniteInteriorTranslateCoverWitness
