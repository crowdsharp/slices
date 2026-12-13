import SpernerFixedPointDag.Specs

open scoped Classical

namespace SpernerFixedPointDag.DiscreteSignChangeGridBracketAdapter


theorem sign_change_grid_bracket_ok : SpernerFixedPointDag.Specs.DiscreteSignChangeGridBracketAdapterSpec := by
  intro N g hN h0 hlast
  by_cases he : g N = 0
  · exact Or.inl he
  · right
    have find (n : ℕ) (hn : g n < 0) :
        ∃ k : ℕ, k < n ∧ 0 ≤ g k ∧ g (k + 1) ≤ 0 := by
      induction n with
      | zero => exact False.elim ((not_lt_of_ge h0) hn)
      | succ n ih =>
        by_cases h : 0 ≤ g n
        · exact ⟨n, Nat.lt_succ_self n, h, hn.le⟩
        · obtain ⟨k, hk, hp, hq⟩ := ih (lt_of_not_ge h)
          exact ⟨k, Nat.lt_trans hk (Nat.lt_succ_self n), hp, hq⟩
    exact find N (lt_of_le_of_ne hlast he)

end SpernerFixedPointDag.DiscreteSignChangeGridBracketAdapter
