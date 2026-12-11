import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Jung Unit-Equilateral Centroid Squared-Circumradius Identity ((m − 1)/(2m)) (`lemma-jung-unit-equilateral-centroid-radius`): Averaging pairwise unit squared distances around the centroid μ gives exact squared circumradius (m − 1)/(2m) < 1/2. -/
def lemma_jung_unit_equilateral_centroid_radius_spec : Prop :=
  ∀ (d m : ℕ) (pts : Fin m → Fin d → ℝ),
    1 ≤ m →
    (∀ i j : Fin m, i ≠ j → ∑ k : Fin d, (pts i k - pts j k) ^ 2 = 1) →
    (∑ i : Fin m, ∑ k : Fin d, (pts i k - ((1 : ℝ) / (m : ℝ)) * ∑ j : Fin m, pts j k) ^ 2) =
      ((m : ℝ) - 1) / 2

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

theorem target_lemma : lemma_jung_unit_equilateral_centroid_radius_spec := by
  intro d m pts hm hh
  have he (i j) : (∑ k,(pts i k-pts j k)^2) = if i=j then 0 else 1 := by
    by_cases h : i=j
    · subst i; simp
    · simpa [h] using hh i j h
  have count (i : Fin m) : (∑ j : Fin m,if i=j then (0:ℝ) else 1) = m-1 := by
    have h (j) : (if i=j then (0:ℝ) else 1) = 1-(if j=i then 1 else 0) := by by_cases e : i=j <;> simp [e,Ne.symm,eq_comm]
    simp [h,Finset.sum_sub_distrib]
  have htot := totalVar pts hm
  simp only [he,count,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at htot
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  apply (mul_left_cancel₀ hp.ne')
  linarith only [htot]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
