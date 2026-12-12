import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Van der Waerden Permanent Lower Bound (`n = 3`):
    every `3×3` doubly stochastic matrix `A` satisfies `C ≤ ∑_{σ : Equiv.Perm (Fin 3)} ∏ i, A i (σ i)`
    (exact `3! / 3^3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
    (∀ i j, 0 ≤ A i j) →
    (∀ i, (∑ j : Fin 3, A i j) = 1) →
    (∀ j, (∑ i : Fin 3, A i j) = 1) →
    C ≤ ∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, A i (σ i)

end SharpBounds

namespace SharpBounds
private def permIndex : Fin 6 → Equiv.Perm (Fin 3) := ![Equiv.refl _,(Equiv.swap 0 1).trans (Equiv.swap 1 2),(Equiv.swap 1 2).trans (Equiv.swap 0 1),Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2]

private theorem permIndex_injective : Function.Injective permIndex := by
  change ∀ a b : Fin 6, permIndex a = permIndex b → a=b
  decide

private noncomputable def permListEquiv : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective permIndex
    ((Fintype.bijective_iff_injective_and_card permIndex).2
      ⟨permIndex_injective, by simp [Fintype.card_perm,Nat.factorial]⟩)

private theorem sum_perms {R : Type*} [AddCommMonoid R] (f : Equiv.Perm (Fin 3) → R) :
    (∑ p, f p) = ∑ i : Fin 6, f (permIndex i) :=
  (permListEquiv.sum_comp f).symm


private theorem convexWeights (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (hr : ∀ i, (∑ j, A i j)=1) (hc : ∀ j, (∑ i, A i j)=1) :
    ∃ w : Fin 6 → ℝ, (∀ k, 0 ≤ w k) ∧ (∑ k, w k)=1 ∧
      ∀ i j, A i j = ∑ k : Fin 6, if permIndex k i=j then w k else 0 := by
  obtain ⟨u,hu,hus,hum⟩ := exists_eq_sum_perm_of_mem_doublyStochastic
    (mem_doublyStochastic_iff_sum.2 ⟨hn,hr,hc⟩)
  refine ⟨u ∘ permIndex,fun k => hu _,?_,?_⟩
  · simpa only [Function.comp_apply, sum_perms u] using hus
  · intro i j
    have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hum
    change ((∑ σ : Equiv.Perm (Fin 3), u σ • σ.permMatrix ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j = A i j at he
    simp only [Matrix.sum_apply,Matrix.smul_apply,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,
      smul_eq_mul,Option.mem_def,Option.some.injEq,mul_ite,mul_one,mul_zero] at he
    rw [sum_perms] at he
    exact he.symm

private theorem orderedCubic {a b c : ℝ} (hc : 0 ≤ c) (hab : b ≤ a) (hbc : c ≤ b) :
    2*(a+b+c)^3 ≤ 9*(a^3+b^3+c^3+3*a*b*c) := by
  have ha : 0 ≤ a := hc.trans (hbc.trans hab)
  have hb : 0 ≤ b := hc.trans hbc
  have hs : 0 ≤ (a-b)^2*(a+b-c)+c*(a-c)*(b-c) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
      (mul_nonneg (mul_nonneg hc (sub_nonneg.mpr (hbc.trans hab))) (sub_nonneg.mpr hbc))
  have h₁ := mul_nonneg (show 0 ≤ a+b by positivity) (sq_nonneg (a-b))
  have h₂ := mul_nonneg (show 0 ≤ a+c by positivity) (sq_nonneg (a-c))
  have h₃ := mul_nonneg (show 0 ≤ b+c by positivity) (sq_nonneg (b-c))
  nlinarith only [hs,h₁,h₂,h₃]

private theorem cubic {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    2*(a+b+c)^3 ≤ 9*(a^3+b^3+c^3+3*a*b*c) := by
  rcases le_total a b with hab|hba
  · rcases le_total b c with hbc|hcb
    · simpa [add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using orderedCubic ha hbc hab
    · rcases le_total a c with hac|hca
      · simpa [add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using orderedCubic ha hcb hac
      · simpa [add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using orderedCubic hc hab hca
  · rcases le_total a c with hac|hca
    · simpa [add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using orderedCubic hb hac hba
    · rcases le_total b c with hbc|hcb
      · simpa [add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using orderedCubic hb hca hbc
      · exact orderedCubic hc hba hcb

private theorem quad (a b c : ℝ) :
    2*(a+b+c)^2 ≤ 3*(a^2+b^2+c^2+a*b+a*c+b*c) := by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

private theorem gridPermanent3 (a b c u v w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : a+b+c+u+v+w = 1) :
    (2:ℝ)/9 ≤
      (a+u)*(a+v)*(a+w) + (b+u)*(b+v)*(b+w) + (c+u)*(c+v)*(c+w)
      + (a+u)*(b+u)*(c+u) + (a+v)*(b+v)*(c+v) + (a+w)*(b+w)*(c+w) := by
  have hX := cubic ha hb hc
  have hY := cubic hu hv hw
  have hXY := mul_le_mul_of_nonneg_right (quad a b c) (show 0 ≤ u+v+w by positivity)
  have hYX := mul_le_mul_of_nonneg_right (quad u v w) (show 0 ≤ a+b+c by positivity)
  have hs3 : (a+b+c+u+v+w)^3=1 := by rw [hs,one_pow]
  nlinarith only [hX,hY,hXY,hYX,hs3]

theorem target_bound : target_pred (2/9) := by
  intro A hn hr hc
  obtain ⟨w,hw,hwt,hA⟩ := convexWeights A hn hr hc
  rw [sum_perms,Fin.sum_univ_six]
  simp only [Fin.prod_univ_three]
  change (2:ℝ)/9 ≤
    A 0 0*A 1 1*A 2 2 + A 0 2*A 1 0*A 2 1 + A 0 1*A 1 2*A 2 0 +
    A 0 1*A 1 0*A 2 2 + A 0 2*A 1 1*A 2 0 + A 0 0*A 1 2*A 2 1
  have h00 : A 0 0 = w 0+w 5 := by
    simpa [Fin.sum_univ_six,permIndex,Equiv.trans_apply,Equiv.swap_apply_def] using hA 0 0
  have h01 : A 0 1 = w 2+w 3 := by
    simpa [Fin.sum_univ_six,permIndex,Equiv.trans_apply,Equiv.swap_apply_def] using hA 0 1
  have h02 : A 0 2 = w 1+w 4 := by
    simpa [Fin.sum_univ_six,permIndex,Equiv.trans_apply,Equiv.swap_apply_def] using hA 0 2
  have h10 : A 1 0 = w 1+w 3 := by
    simpa [Fin.sum_univ_six,permIndex,Equiv.trans_apply,Equiv.swap_apply_def] using hA 1 0
  have h11 : A 1 1 = w 0+w 4 := by
    simpa [Fin.sum_univ_six,permIndex,Equiv.trans_apply,Equiv.swap_apply_def] using hA 1 1
  have h12 : A 1 2 = w 2+w 5 := by
    simpa [Fin.sum_univ_six,permIndex,Equiv.trans_apply,Equiv.swap_apply_def] using hA 1 2
  have h20 : A 2 0 = w 2+w 4 := by
    simpa [Fin.sum_univ_six,permIndex,Equiv.trans_apply,Equiv.swap_apply_def] using hA 2 0
  have h21 : A 2 1 = w 1+w 5 := by
    simpa [Fin.sum_univ_six,permIndex,Equiv.trans_apply,Equiv.swap_apply_def] using hA 2 1
  have h22 : A 2 2 = w 0+w 3 := by
    simpa [Fin.sum_univ_six,permIndex,Equiv.trans_apply,Equiv.swap_apply_def] using hA 2 2
  rw [h00,h01,h02,h10,h11,h12,h20,h21,h22]
  have hsum : w 0+w 1+w 2+w 3+w 4+w 5 = 1 := by
    simpa [Fin.sum_univ_six,add_assoc] using hwt
  have h := gridPermanent3 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
    (hw _) (hw _) (hw _) (hw _) (hw _) (hw _) hsum
  simpa only [mul_comm,mul_left_comm,mul_assoc] using h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
