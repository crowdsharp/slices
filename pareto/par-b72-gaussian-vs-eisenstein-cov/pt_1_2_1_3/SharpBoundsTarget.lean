import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Euclidean Covering Norm Frontier: ℤ[i] (c₁) vs. ℤ[ω] (c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  (∀ x y : ℝ, ∃ a b : ℤ, (x - (a : ℝ)) ^ 2 + (y - (b : ℝ)) ^ 2 ≤ c1) ∧ (∀ x y : ℝ, ∃ a b : ℤ, (x - (a : ℝ) - (b : ℝ) / 2) ^ 2 + (y - (b : ℝ) * Real.sqrt 3 / 2) ^ 2 ≤ c2)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private theorem diskSplit (u v : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2)
    (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    u^2 + (3/4:ℝ)*v^2 ≤ 1/3 ∨ (1/2-u)^2 + (3/4:ℝ)*(1-v)^2 ≤ 1/3 := by
  by_cases hsmall : v ≤ 1/3
  · left
    have ha := pow_le_pow_left₀ hu hu' 2
    have hb := pow_le_pow_left₀ hv hsmall 2
    nlinarith only [ha,hb]
  · have hprod : 0 ≤ (v-1/3)*(2/3-v) := mul_nonneg (by linarith) (by linarith)
    by_cases hl : u ≤ 1-(3/2:ℝ)*v
    · left
      have hs := pow_le_pow_left₀ hu hl 2
      nlinarith only [hprod,hs]
    · right
      have hr : 1/2-u ≤ (3/2:ℝ)*v-1/2 := by linarith
      have hs := pow_le_pow_left₀ (sub_nonneg.mpr hu') hr 2
      nlinarith only [hprod,hs]

theorem target_point : pareto_pred (1/2 : ℝ) (1/3 : ℝ) := by
  constructor
  · intro x y
    refine ⟨round x, round y, ?_⟩
    have hx := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round x) 2
    have hy := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round y) 2
    rw [sq_abs] at hx hy
    nlinarith only [hx,hy]
  · intro x y
    let h : ℝ := Real.sqrt 3 / 2
    have hh : 0 < h := by dsimp [h]; positivity
    have hs (w : ℝ) : (h*w)^2 = (3/4:ℝ)*w^2 := by
      rw [mul_pow]
      have hc : h^2 = (3/4:ℝ) := by
        dsimp [h]
        rw [div_pow,Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hc]
    let b₀ := round (y/h)
    let a₀ := round (x-(b₀:ℝ)/2)
    let u := x-(b₀:ℝ)/2-(a₀:ℝ)
    let v := y/h-(b₀:ℝ)
    have hu : |u| ≤ 1/2 := abs_sub_round _
    have hv : |v| ≤ 1/2 := abs_sub_round _
    have hy : y-(b₀:ℝ)*h = h*v := by
      dsimp [v]
      field_simp [hh.ne']
      <;> ring
    have hd (a b : ℤ) :
        (x-(a:ℝ)-(b:ℝ)/2)^2+(y-(b:ℝ)*Real.sqrt 3/2)^2 =
          (u+(a₀:ℝ)-(a:ℝ)+((b₀:ℝ)-(b:ℝ))/2)^2 +
          (h*v+((b₀:ℝ)-(b:ℝ))*h)^2 := by
      have hx : x-(a:ℝ)-(b:ℝ)/2 = u+(a₀:ℝ)-(a:ℝ)+((b₀:ℝ)-(b:ℝ))/2 := by
        dsimp [u]
        ring
      have hz : y-(b:ℝ)*Real.sqrt 3/2 = h*v+((b₀:ℝ)-(b:ℝ))*h := by
        rw [← hy]
        dsimp [h]
        ring
      rw [hx,hz]
    rcases diskSplit |u| |v| (abs_nonneg _) hu (abs_nonneg _) hv with hc|hc
    · refine ⟨a₀,b₀,?_⟩
      rw [hd]
      have he : (u+(a₀:ℝ)-(a₀:ℝ)+((b₀:ℝ)-(b₀:ℝ))/2)^2 +
          (h*v+((b₀:ℝ)-(b₀:ℝ))*h)^2 = u^2+(h*v)^2 := by ring
      rw [he,hs]
      simpa only [sq_abs] using hc
    · have hn : ∃ a b : ℤ, (x-(a:ℝ)-(b:ℝ)/2)^2 +
          (y-(b:ℝ)*Real.sqrt 3/2)^2 = (1/2-|u|)^2+(h*(1-|v|))^2 := by
        by_cases hu' : 0 ≤ u <;> by_cases hv' : 0 ≤ v
        · refine ⟨a₀,b₀+1,?_⟩
          rw [hd,Int.cast_add,Int.cast_one,abs_of_nonneg hu',abs_of_nonneg hv']
          ring
        · refine ⟨a₀+1,b₀-1,?_⟩
          rw [hd,Int.cast_add,Int.cast_sub,Int.cast_one,abs_of_nonneg hu',
            abs_of_nonpos (by linarith : v ≤ 0)]
          ring
        · refine ⟨a₀-1,b₀+1,?_⟩
          rw [hd,Int.cast_add,Int.cast_sub,Int.cast_one,abs_of_nonpos (by linarith : u ≤ 0),
            abs_of_nonneg hv']
          ring
        · refine ⟨a₀,b₀-1,?_⟩
          rw [hd,Int.cast_sub,Int.cast_one,abs_of_nonpos (by linarith : u ≤ 0),
            abs_of_nonpos (by linarith : v ≤ 0)]
          ring
      obtain ⟨a,b,heb⟩ := hn
      refine ⟨a,b,?_⟩
      rw [heb,hs]
      exact hc


end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
