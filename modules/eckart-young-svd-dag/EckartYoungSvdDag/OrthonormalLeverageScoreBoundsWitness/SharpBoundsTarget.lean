import EckartYoungSvdDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace EckartYoungSvdDag.OrthonormalLeverageScoreBoundsWitness

/- Adapts the frame-energy proof from albenweeks lemma #5395. -/
private theorem frameEnergy {n k : ℕ} (U : Fin n → Fin k → ℝ) (v : Fin k → ℝ)
    (h : ∀ r s : Fin k,(∑ i,U i r*U i s)=if r=s then 1 else 0) :
    (∑ i,(∑ r,U i r*v r)^2) = ∑ r,(v r)^2 := by
  classical
  let g (i : Fin n) := ∑ r,U i r*v r
  have normal (r : Fin k) : (∑ i,U i r*g i)=v r := by
    calc
      _ = ∑ i,∑ s,(U i r*U i s)*v s := by simp only [g,Finset.mul_sum,mul_assoc]
      _ = ∑ s,∑ i,(U i r*U i s)*v s := Finset.sum_comm
      _ = ∑ s,(if r=s then (1:ℝ) else 0)*v s := by simp only [←Finset.sum_mul,h]
      _ = _ := by simp [ite_mul]
  calc
    _ = ∑ i,∑ r,(U i r*g i)*v r := by
      apply Finset.sum_congr rfl; intro i _
      rw [pow_two]
      change (∑ r,U i r*v r)*g i = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = ∑ r,∑ i,(U i r*g i)*v r := Finset.sum_comm
    _ = _ := by simp only [←Finset.sum_mul,normal,pow_two]

theorem orthonormal_leverage_ok : Specs.OrthonormalLeverageScoreBoundsWitnessSpec := by
  intro n k U h
  classical
  constructor
  · intro i
    refine ⟨Finset.sum_nonneg (fun r _ => sq_nonneg _), ?_⟩
    let l := ∑ r, (U i r)^2
    have same : (∑ r, U i r * U i r) = l := by simp [l, pow_two]
    have he := frameEnergy U (U i) h
    have hle := Finset.single_le_sum (f := fun t : Fin n => (∑ r, U t r * U i r)^2)
      (fun t _ => sq_nonneg _) (Finset.mem_univ i)
    rw [same, he] at hle
    change l ^ 2 ≤ l at hle
    change l ≤ 1
    by_contra! hc
    nlinarith [mul_pos (sub_pos.mpr hc) (lt_trans zero_lt_one hc)]
  · rw [Finset.sum_comm]
    simp [pow_two, h]

#print axioms orthonormal_leverage_ok
end EckartYoungSvdDag.OrthonormalLeverageScoreBoundsWitness
