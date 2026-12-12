import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Shapiro Cyclic Inequality Frontier: Variables n vs. Lower Bound n / 2 -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 1 < y ∧ ∃ (n : ℕ), 3 ≤ n ∧ n ≤ 12 ∧ x ≤ (n : ℝ) ∧ ∀ [NeZero n] (a : ZMod n → ℝ), (∀ i, 0 < a i) → y ≤ ∑ i : ZMod n, a i / (a (i + 1) + a (i + 2))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private theorem sum_fin12 (f : Fin 12 → ℝ) : (∑ i, f i) = f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+(f 7+(f 8+(f 9+(f 10+(f 11))))))))))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

private theorem shapiro12_three (a : ZMod 12 → ℝ) (ha : ∀ i, 0 < a i) :
    (3:ℝ) ≤ ∑ i : ZMod 12, a i/(a (i+1)+a (i+2)) := by
  let s : ℝ := ∑ i : ZMod 12, a i
  let d : ZMod 12 → ℝ := fun i => a i*(a (i+1)+a (i+2))
  let x : ℝ := a 0+a 3+a 6+a 9
  let y : ℝ := a 1+a 4+a 7+a 10
  let z : ℝ := a 2+a 5+a 8+a 11
  have hx : s = x+y+z := by
    change (∑ i : Fin 12, (fun j : Fin 12 => a (show ZMod 12 from j)) i) = x+y+z
    rw [sum_fin12]
    change a 0+(a 1+(a 2+(a 3+(a 4+(a 5+(a 6+(a 7+(a 8+(a 9+(a 10+(a 11))))))))))) = x+y+z
    dsimp [x,y,z]
    ring
  have hdenom : (∑ i : ZMod 12, d i) ≤ x*y+x*z+y*z := by
    change (∑ i : Fin 12, (fun j : Fin 12 => d (show ZMod 12 from j)) i) ≤ x*y+x*z+y*z
    rw [sum_fin12]
    change a 0*(a 1+a 2)+(a 1*(a 2+a 3)+(a 2*(a 3+a 4)+(a 3*(a 4+a 5)+(a 4*(a 5+a 6)+(a 5*(a 6+a 7)+(a 6*(a 7+a 8)+(a 7*(a 8+a 9)+(a 8*(a 9+a 10)+(a 9*(a 10+a 11)+(a 10*(a 11+a 0)+(a 11*(a 0+a 1)))))))))))) ≤ x*y+x*z+y*z
    apply sub_nonneg.mp
    have hnonneg : (0:ℝ) ≤ a 0*a 4+a 0*a 5+a 0*a 7+a 0*a 8+a 1*a 5+a 1*a 6+a 1*a 8+a 1*a 9+a 2*a 6+a 2*a 7+a 2*a 9+a 2*a 10+a 3*a 7+a 3*a 8+a 3*a 10+a 3*a 11+a 4*a 8+a 4*a 9+a 4*a 11+a 5*a 9+a 5*a 10+a 6*a 10+a 6*a 11+a 7*a 11 := by
      repeat' apply add_nonneg
      all_goals exact mul_nonneg (ha _).le (ha _).le
    convert hnonneg using 1
    dsimp [x,y,z,d]
    ring
  have hquad : 3*(∑ i : ZMod 12, d i) ≤ s^2 := by
    rw [hx]
    nlinarith only [hdenom,sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  have hd : ∀ i : ZMod 12, 0 < d i :=
    fun i => mul_pos (ha i) (add_pos (ha (i+1)) (ha (i+2)))
  have hs : 0 < (∑ i : ZMod 12, d i) :=
    Finset.sum_pos (fun i _ => hd i) Finset.univ_nonempty
  have ho : ∀ i : ZMod 12, (a i)^2/d i = a i/(a (i+1)+a (i+2)) := by
    intro i
    dsimp [d]
    field_simp [(ha i).ne', (add_pos (ha (i+1)) (ha (i+2))).ne']
  have hc := Finset.sq_sum_div_le_sum_sq_div Finset.univ a
    (g := d) (fun i _ => hd i)
  simp_rw [ho] at hc
  exact ((le_div_iff₀ hs).2 hquad).trans hc

theorem target_point : pareto_pred (12:ℝ) (3:ℝ) := by
  refine ⟨by norm_num,by norm_num,12,by norm_num,le_rfl,by norm_num,?_⟩
  intro _ a ha
  exact shapiro12_three a ha

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
