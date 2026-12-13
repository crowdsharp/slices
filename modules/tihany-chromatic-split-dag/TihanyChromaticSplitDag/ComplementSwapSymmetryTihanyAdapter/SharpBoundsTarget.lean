import TihanyChromaticSplitDag.Specs

open scoped Classical

namespace TihanyChromaticSplitDag.ComplementSwapSymmetryTihanyAdapter


theorem swap_st_tihany_ok : TihanyChromaticSplitDag.Specs.ComplementSwapSymmetryTihanyAdapterSpec := by
  intro n s t adj S h
  refine ⟨Finset.univ \ S, h.2, ?_⟩
  have he : Finset.univ \ (Finset.univ \ S) = S := by
    ext i
    simp
  simpa only [he] using h.1

end TihanyChromaticSplitDag.ComplementSwapSymmetryTihanyAdapter
