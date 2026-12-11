import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Jung Squared-Circumradius Factor for Unit-Diameter Finite Sets (min_c max_i ‖x_i − c‖₂² ≤ C) (`jung-squared-circumradius-ceiling`):
    Exact sharp dimension-free constant C = 1/2 bounding mean squared distance to the centroid of any unit-diameter point set. -/
def JungSquaredCircumradiusCeilingBound (C : ℝ) : Prop :=
  ∀ (d m : ℕ) (pts : Fin m → Fin d → ℝ),
    1 ≤ m →
    (∀ i j : Fin m, ∑ k : Fin d, (pts i k - pts j k) ^ 2 ≤ 1) →
    (((1 : ℝ) / (m : ℝ)) * ∑ i : Fin m, ∑ k : Fin d,
      (pts i k - ((1 : ℝ) / (m : ℝ)) * ∑ j : Fin m, pts j k) ^ 2) ≤ C

end SharpBounds

namespace SharpBounds
private theorem rotateSum {m d : ℕ} (f : Fin m → Fin m → Fin d → ℝ) :
    (∑ i,∑ j,∑ k,f i j k) = ∑ k,∑ i,∑ j,f i j k := by
  calc
    _ = ∑ i,∑ k,∑ j,f i j k := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm
private theorem totalVar {m d : ℕ} (pts : Fin m → Fin d → ℝ) (hm : 0<m) :
    (2*(m:ℝ))*(∑ i,∑ k,(pts i k-(1/(m:ℝ))*∑ j,pts j k)^2) =
    ∑ i,∑ j,∑ k,(pts i k-pts j k)^2 := by
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have coord (u : Fin m → ℝ) : (2*(m:ℝ))*(∑ i,(u i-(1/(m:ℝ))*∑ j,u j)^2) = ∑ i,∑ j,(u i-u j)^2 := by
    let a := (1/(m:ℝ))*∑ j,u j
    have hsum : (∑ j,u j) = (m:ℝ)*a := by dsimp [a]; field_simp
    have left (i) : (u i-a)^2 = (u i)^2 - u i*(2*a) + a^2 := by ring
    have right (i j) : (u i-u j)^2 = (u i)^2 - (2*u i)*u j + (u j)^2 := by ring
    change (2*(m:ℝ))*(∑ i,(u i-a)^2) = _
    simp only [left,right,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,←Finset.sum_mul,hsum]
    ring
  rw [Finset.sum_comm,Finset.mul_sum,rotateSum]
  exact Finset.sum_congr rfl (fun k _ => coord (fun i => pts i k))

theorem target_bound : JungSquaredCircumradiusCeilingBound (1/2) := by
  intro d m pts hm hh
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hh i j))
  rw [← totalVar pts hm] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  rw [one_div_mul_eq_div,div_le_iff₀ hp]
  apply (le_of_mul_le_mul_right · hp)
  nlinarith only [hsum]
end SharpBounds

#print axioms SharpBounds.target_bound
