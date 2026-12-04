import Pass77Abel
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace TwinBrunSieve.Certificate77
open Filter Topology
noncomputable def brunTerm (n : ℕ) : ℝ :=
  if n.Prime ∧ (n+2).Prime then (1/(n:ℝ)+1/((n:ℝ)+2)) else 0
noncomputable def brunConstant : ℝ := ∑' n : ℕ, brunTerm n
theorem brunTerm_nonneg (n : ℕ) : 0 ≤ brunTerm n := by
  unfold brunTerm
  split_ifs <;> positivity
theorem brunPrefix_mono : Monotone brunPrefix := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rcases mem_twinPrimeInterval.mp hp with ⟨h1,h2,h3,h4⟩
    exact mem_twinPrimeInterval.mpr ⟨h1,h2,h3,by linarith⟩
  · intros; positivity

theorem range_le_prefix (N : ℕ) : ∑ n ∈ Finset.range N, brunTerm n ≤ brunPrefix N := by
  classical
  unfold brunTerm brunPrefix
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hn,h1,h2⟩
    have h := Finset.mem_range.mp hn
    exact mem_twinPrimeInterval.mpr ⟨h1,h2,by exact_mod_cast h1.pos,by simpa using (show (p:ℝ) ≤ N by exact_mod_cast h.le)⟩
  · intros; positivity

end TwinBrunSieve.Certificate77
