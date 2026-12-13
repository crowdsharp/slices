import TihanyChromaticSplitDag.Specs

open scoped Classical

namespace TihanyChromaticSplitDag.ThreeLeSLeTTihanySplittingGate

open TihanyChromaticSplitDag.Specs

theorem s3_le_t_tihany_gate_ok : TihanyChromaticSplitDag.Specs.ThreeLeSLeTTihanySplittingGateSpec := by
  intro h22 h2 hswap h3 n s t adj hs ht hloop hsym hclique hchrom
  have ordered (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
      (hk : ¬ ∃ K : Finset (Fin n), K.card = a + b - 1 ∧
        ∀ u ∈ K, ∀ v ∈ K, u ≠ v → adj u v = true)
      (hc : HasChromaticAtLeast adj Finset.univ (a + b - 1)) :
      ∃ S : Finset (Fin n), HasChromaticAtLeast adj S a ∧
        HasChromaticAtLeast adj (Finset.univ \ S) b := by
    by_cases ha2 : a = 2
    · subst a
      by_cases hb2 : b = 2
      · subst b
        exact h22 n adj hloop hsym hk hc
      · exact h2 n b adj hab hloop hsym hk hc
    · exact h3 n a b adj (by omega) hab hloop hsym hk hc
  by_cases hst : s ≤ t
  · exact ordered s t hs hst hclique hchrom
  · obtain ⟨S, hS⟩ := ordered t s ht (by omega)
      (by simpa only [Nat.add_comm t s] using hclique)
      (by simpa only [Nat.add_comm t s] using hchrom)
    exact hswap n t s adj S hS

end TihanyChromaticSplitDag.ThreeLeSLeTTihanySplittingGate
