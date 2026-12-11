import Mathlib.Basic.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Gerzon's universal bound on equiangular lines in `ℝ^d`:
    for all `d ≥ 1`, any `M` equiangular unit vectors satisfy `M ≤ C · d · (d + 1)`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (d M : ℕ) (v : Fin M → Fin d → ℝ) (α : ℝ),
    1 ≤ d → 0 ≤ α → α < 1 →
    (∀ i : Fin M, (∑ k : Fin d, (v i k) ^ 2) = 1) →
    (∀ i j : Fin M, i ≠ j → |∑ k : Fin d, v i k * v j k| = α) →
    (M : ℝ) ≤ C * (d : ℝ) * ((d : ℝ) + 1)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1/2) := by
  classical
  intro d M v a hd ha h1 hu hh
  let u (i : Fin M) : Sym2 (Fin d) → ℝ := Sym2.lift ⟨fun k l => v i k*v i l, fun _ _ => mul_comm _ _⟩
  have lin : LinearIndependent ℝ u := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc r
    have entries (k l : Fin d) : ∑ i, c i*(v i k*v i l) = 0 := by
      simpa [u,Finset.sum_apply,Sym2.lift_mk] using congrFun hc (Sym2.mk k l)
    let g (i j : Fin M) := ∑ k, v i k*v j k
    have row (j : Fin M) : ∑ i, c i * (g i j)^2 = 0 := by
      have expand (i : Fin M) : c i * (g i j)^2 =
          ∑ k, ∑ l, (c i*(v i k*v i l))*(v j k*v j l) := by
        simp only [g,sq,Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring
      simp_rw [expand]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro l _
      rw [← Finset.sum_mul, entries, zero_mul]
    have eqn (j : Fin M) : (1-a^2)*c j + (∑ i, c i)*a^2 = 0 := by
      have part (i : Fin M) : c i*(g i j)^2 = c i*a^2 + (if i=j then (1-a^2)*c j else 0) := by
        by_cases h : i=j
        · subst i
          have hj : g j j = 1 := by simpa [g,sq] using hu j
          rw [hj,if_pos rfl]; ring
        · have hij : (g i j)^2 = a^2 := by rw [← hh i j h,sq_abs]
          rw [hij,if_neg h,add_zero]
      have z := row j
      simp_rw [part] at z
      simpa [Finset.sum_add_distrib,← Finset.sum_mul,add_comm] using z
    have hpos : 0 < 1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr h1) (by linarith : 0 < 1+a)]
    have same (i : Fin M) : c i = c r := by
      apply mul_left_cancel₀ hpos.ne' (a := 1-a^2)
      linarith only [eqn i,eqn r]
    have total : (∑ i, c i) = (M:ℝ)*c r := by calc
      _ = ∑ _i : Fin M, c r := Finset.sum_congr rfl (fun i _ => same i)
      _ = _ := by simp
    have er := eqn r
    rw [total] at er
    have hp : 0 < 1-a^2+(M:ℝ)*a^2 := add_pos_of_pos_of_nonneg hpos (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    exact (mul_eq_zero.mp (show (1-a^2+(M:ℝ)*a^2)*c r = 0 by linarith only [er])).resolve_left hp.ne'
  have dim := lin.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card,Sym2.card,Fintype.card_fin,Fintype.card_fin,Nat.choose_two_right] at dim
  rw [Nat.add_sub_cancel] at dim
  have nh : 2*M ≤ (d+1)*d := by omega
  have rh : (2:ℝ)*M ≤ ((d:ℝ)+1)*d := by exact_mod_cast nh
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
