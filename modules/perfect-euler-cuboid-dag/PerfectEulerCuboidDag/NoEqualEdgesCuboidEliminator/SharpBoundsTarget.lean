import PerfectEulerCuboidDag.Specs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic

open scoped Classical

namespace PerfectEulerCuboidDag.NoEqualEdgesCuboidEliminator


private lemma no_equal_square (a d : ℕ) (ha : 1 ≤ a) (he : a^2+a^2=d^2) : False := by
  let q : ℚ := (d : ℚ) / (a : ℚ)
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0<a)
  have heR : (a : ℝ)^2+(a : ℝ)^2=(d : ℝ)^2 := by exact_mod_cast he
  have hq : (q : ℝ)^2=2 := by
    dsimp [q]
    push_cast
    field_simp
    linarith only [heR]
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by
    dsimp [q]
    push_cast
    positivity
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hqS : (q : ℝ) = Real.sqrt 2 := by
    exact le_antisymm ((sq_le_sq₀ hq0 (Real.sqrt_nonneg _)).mp (hq.trans hs.symm).le)
      ((sq_le_sq₀ (Real.sqrt_nonneg _) hq0).mp (hs.trans hq.symm).le)
  exact irrational_sqrt_two ⟨q,hqS⟩

theorem no_equal_edges_cuboid_ok : PerfectEulerCuboidDag.Specs.NoEqualEdgesCuboidEliminatorSpec := by

  rintro a b c ⟨ha,hb,hc,⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩,hg⟩
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact no_equal_square a u ha hu
  · rintro rfl
    exact no_equal_square a v ha hv
  · rintro rfl
    exact no_equal_square b w hb hw


end PerfectEulerCuboidDag.NoEqualEdgesCuboidEliminator
