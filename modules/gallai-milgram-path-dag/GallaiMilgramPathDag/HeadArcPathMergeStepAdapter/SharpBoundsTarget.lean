import GallaiMilgramPathDag.Specs
import Mathlib.Data.Fin.Tuple.Basic

/- Adapts the head-arc construction from albenweeks's CrowdSharp lemma #2063. -/
namespace GallaiMilgramPathDag.HeadArcPathMergeStepAdapter

theorem head_arc_merge_ok : Specs.HeadArcPathMergeStepAdapterSpec := by
  intro n len arc head path fresh injective edges first
  dsimp
  refine ⟨Fin.cons_injective_of_injective ?_ injective, ?_⟩
  · rintro ⟨i, hi⟩
    exact fresh i hi
  · exact fun j => Fin.cases first (fun i => edges i) j

#print axioms head_arc_merge_ok
end GallaiMilgramPathDag.HeadArcPathMergeStepAdapter
