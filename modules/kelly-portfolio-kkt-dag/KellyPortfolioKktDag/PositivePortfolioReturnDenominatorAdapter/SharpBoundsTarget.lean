import KellyPortfolioKktDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace KellyPortfolioKktDag.PositivePortfolioReturnDenominatorAdapter


theorem pos_portfolio_denom_ok : KellyPortfolioKktDag.Specs.PositivePortfolioReturnDenominatorAdapterSpec := by
  classical
  intro S d R w _ hR hw hs s
  have hp : ∃ j : Fin d, 0 < w j := by
    by_contra! h
    have hz (j : Fin d) : w j = 0 := le_antisymm (h j) (hw j)
    simp [hz] at hs
  obtain ⟨j, hj⟩ := hp
  exact (mul_pos hj (hR s j)).trans_le
    (Finset.single_le_sum (fun i _ => mul_nonneg (hw i) (hR s i).le) (Finset.mem_univ j))

end KellyPortfolioKktDag.PositivePortfolioReturnDenominatorAdapter
