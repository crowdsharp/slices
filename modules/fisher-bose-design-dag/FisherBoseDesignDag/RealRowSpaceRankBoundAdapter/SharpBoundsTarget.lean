import FisherBoseDesignDag.Specs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

open scoped Classical

namespace FisherBoseDesignDag.RealRowSpaceRankBoundAdapter


theorem real_row_rank_cap_ok : FisherBoseDesignDag.Specs.RealRowSpaceRankBoundAdapterSpec := by
  classical
  intro v b R h
  have hli : LinearIndependent ℝ R := Fintype.linearIndependent_iff.mpr (by
    intro c hc
    apply h c
    intro j
    have hj := congrFun hc j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hj)
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hli.fintype_card_le_finrank

end FisherBoseDesignDag.RealRowSpaceRankBoundAdapter
