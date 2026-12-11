import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.LinearCombination

open scoped Classical

namespace CrowdSharp.Lemmas

/-- 𝔽₃^d Affine Line Characterization (x + y + z = 0 in (ℤ/3ℤ)^d with x, y, z Not All Equal ⟹ Pairwise Distinct) (`lemma-f3-line-three-distinct-sum-zero`): Proves that in characteristic 3, any solution to x + y + z = 0 in (ZMod 3)^d has either x = y = z or all three points pairwise distinct. -/
def lemma_f3_line_three_distinct_sum_zero_spec : Prop :=
  ∀ {d : ℕ} (x y z : Fin d → ZMod 3),
    x + y + z = 0 → (x = y ∨ y = z ∨ x = z) → (x = y ∧ y = z)

theorem target_lemma : lemma_f3_line_three_distinct_sum_zero_spec := by
  intro d x y z hsum hdup
  have tripleZero (a : ZMod 3) : 3 * a = 0 := by
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul]
  rcases hdup with hin | hin | hin
  · subst y
    refine ⟨rfl, ?_⟩
    funext i
    have h := congrFun hsum i
    simp only [Pi.add_apply, Pi.zero_apply] at h
    linear_combination tripleZero (x i) - h
  · subst z
    refine ⟨?_, rfl⟩
    funext i
    have h := congrFun hsum i
    simp only [Pi.add_apply, Pi.zero_apply] at h
    linear_combination h - tripleZero (y i)
  · subst z
    have hxy : x = y := by
      funext i
      have h := congrFun hsum i
      simp only [Pi.add_apply, Pi.zero_apply] at h
      linear_combination tripleZero (x i) - h
    exact ⟨hxy, hxy.symm⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
