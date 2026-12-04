import Pass69Trial

namespace TwinBrunSieve.Certificate69

/-- Keep arithmetic on block endpoints separate from reduction of the summand. -/
theorem joinBlocks (f : ℕ → ℕ) (lo mid a b len left right total : ℕ)
    (hm : mid = lo+a) (hl : len = a+b) (hv : left+right = total)
    (h₁ : blockSum f lo a = left) (h₂ : blockSum f mid b = right) :
    blockSum f lo len = total := by
  subst mid
  subst len
  rw [blockSum_add, h₁, h₂, hv]

end TwinBrunSieve.Certificate69
