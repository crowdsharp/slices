import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- @donor: doeblin-uniform-floor-contraction | Exact finite Markov contraction under a uniform entrywise floor. -/
theorem doeblin_uniform_floor {n : ℕ} (ε : ℝ) (P : Fin n → Fin n → ℝ) (u v : Fin n → ℝ)
    (hentry : ∀ i j, ε ≤ P i j) (hrow : ∀ i, (∑ j, P i j) = 1)
    (hmass : (∑ i, u i) = ∑ i, v i) :
    (∑ j, |∑ i, (u i-v i)*P i j|) ≤ (1-(n:ℝ)*ε)*(∑ i, |u i-v i|) := by
  let d (i : Fin n) := u i-v i
  have hd : (∑ i, d i) = 0 := by simp [d, Finset.sum_sub_distrib, hmass]
  have hremove (j : Fin n) : (∑ i, d i*P i j) = ∑ i, d i*(P i j-ε) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hd, zero_mul, sub_zero]
  have hr (i : Fin n) : (∑ j, (P i j-ε)) = 1-(n:ℝ)*ε := by
    simp only [Finset.sum_sub_distrib, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∑ j, |∑ i, d i*P i j|) ≤ (1-(n:ℝ)*ε)*(∑ i, |d i|)
  calc
    _ = ∑ j, |∑ i, d i*(P i j-ε)| := by simp only [hremove]
    _ ≤ ∑ j, ∑ i, |d i| * (P i j-ε) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ ∑ i, |d i*(P i j-ε)| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hentry i j))]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hr, ← Finset.sum_mul]
      ring

example (P : Fin 2 → Fin 2 → ℝ) (u v : Fin 2 → ℝ)
    (hentry : ∀ i j, (1/8 : ℝ) ≤ P i j) (hrow : ∀ i, (∑ j, P i j) = 1)
    (hmass : (∑ i, u i) = ∑ i, v i) :
    (∑ j, |∑ i, (u i-v i)*P i j|) ≤ (1-(2:ℝ)*(1/8))*(∑ i, |u i-v i|) :=
  doeblin_uniform_floor (1/8) P u v hentry hrow hmass
/- @end_donor -/

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-doeblin-tv-contraction-n16-eps-1-113` — Markov Chains · Doeblin Ergodic Contraction):
    Doeblin 16-State Markov TV Contraction Constant at Entrywise Floor ε = 1/113.
    W. Doeblin's (1937) exact L¹ contraction coefficient 1 − 16ε = 97/113 for 16-state stochastic kernels with P_{ij} ≥ 1/113, improving single-column coupling 1 − ε = 112/113. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (P : Fin 16 → Fin 16 → ℝ) (u v : Fin 16 → ℝ),
    (∀ i j : Fin 16, ((1 : ℝ) / (113 : ℝ)) ≤ P i j) →
    (∀ i : Fin 16, (∑ j : Fin 16, P i j) = 1) →
    (∑ i : Fin 16, u i) = (∑ i : Fin 16, v i) →
    (∑ j : Fin 16, |∑ i : Fin 16, (u i - v i) * P i j|) ≤ C * (∑ i : Fin 16, |u i - v i|)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (97/113 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro P u v hP hrow hmass
  have h := doeblin_uniform_floor (1/113 : ℝ) P u v hP hrow hmass
  norm_num at h ⊢
  exact h

theorem lower_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : (97/113 : ℝ) ≤ C := by
  let P (i j : Fin 16) : ℝ := (1/113 : ℝ) + if i=j then (97/113 : ℝ) else 0
  let u (i : Fin 16) : ℝ := if i=0 then 1 else 0
  let v (i : Fin 16) : ℝ := if i=1 then 1 else 0
  have h01 : (0 : Fin 16) ≠ 1 := by decide
  have hmass : (∑ i, u i) = ∑ i, v i := by simp [u, v]
  have hw := hc.2 P u v (by intro i j; dsimp [P]; split_ifs <;> norm_num)
    (by
      intro i
      norm_num [P, Finset.sum_add_distrib, Finset.sum_const, Fintype.card_fin, Fintype.sum_ite_eq])
    hmass
  have ht (j : Fin 16) :
      (∑ i, (u i-v i)*P i j) = (u j-v j)*(97/113 : ℝ) := by
    calc
      _ = (∑ i, (u i-v i)*(1/113 : ℝ)) + ∑ i, if i=j then (u i-v i)*(97/113 : ℝ) else 0 := by
        simp only [P, mul_add, Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i=j <;> simp [hi]
      _ = _ := by
        simp only [← Finset.sum_mul, Finset.sum_sub_distrib, hmass, sub_self, zero_mul, zero_add,
          Fintype.sum_ite_eq']
  have hpos : 0 < (∑ i, |u i-v i|) := by
    have hone : |u 0-v 0| = 1 := by norm_num [u, v, h01]
    have hsum := Finset.single_le_sum (f := fun i => |u i-v i|)
      (fun i _ => abs_nonneg (u i-v i)) (Finset.mem_univ (0 : Fin 16))
    rw [hone] at hsum
    exact lt_of_lt_of_le (by norm_num) hsum
  simp only [ht, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (97/113 : ℝ)), ← Finset.sum_mul] at hw
  rw [mul_comm (∑ i, |u i-v i|) (97/113 : ℝ)] at hw
  exact le_of_mul_le_mul_right hw hpos

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
