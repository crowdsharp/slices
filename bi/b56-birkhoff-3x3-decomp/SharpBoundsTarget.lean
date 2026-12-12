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

/-- Airtight Mathlib-bound spec for Birkhoff–von Neumann Decomposition (`n = 3`):
    every `3×3` doubly stochastic matrix is a convex combination of at most `C` permutation matrices. -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
    (∀ i j, 0 ≤ A i j) →
    (∀ i, (∑ j : Fin 3, A i j) = 1) →
    (∀ j, (∑ i : Fin 3, A i j) = 1) →
    ∃ (S : Finset (Equiv.Perm (Fin 3))) (w : Equiv.Perm (Fin 3) → ℝ),
      (S.card : ℝ) ≤ C ∧ (∀ σ ∈ S, 0 ≤ w σ) ∧ (∑ σ ∈ S, w σ) = 1 ∧
      ∀ i j : Fin 3, A i j = ∑ σ ∈ S, if σ i = j then w σ else 0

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

theorem target_bound : target_pred (5) := by
  intro A hn hr hc
  obtain ⟨w,hw,hwt,hA⟩ := convexWeights A hn hr hc
  let d := min (w 0) (min (w 1) (w 2))
  let v (i : Fin 6) := if i.val<3 then w i-d else w i+d
  have hd : 0 ≤ d := le_min (hw _) (le_min (hw _) (hw _))
  have hd0 : d ≤ w 0 := min_le_left _ _
  have hd1 : d ≤ w 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : d ≤ w 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hv : ∀ i, 0 ≤ v i := by
    intro i
    fin_cases i <;> norm_num [v] <;> first
    | linarith only [hd0,hd1,hd2]
    | exact add_nonneg (hw _) hd
  have hvs : (∑ k : Fin 6, v k)=1 := by
    have h := hwt
    norm_num [Fin.sum_univ_six,v] at h ⊢
    linarith only [h]
  have hval (i j : Fin 3) : A i j = ∑ k : Fin 6, if permIndex k i=j then v k else 0 := by
    have h := hA i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_six,v,permIndex,Equiv.trans_apply,Equiv.swap_apply_def] at h ⊢ <;>
      linarith only [h]
  have hz : ∃ i, v i = 0 := by
    by_cases h : w 0 ≤ min (w 1) (w 2)
    · exact ⟨0, by norm_num [v,d,min_eq_left h]⟩
    have hd' : d = min (w 1) (w 2) := min_eq_right (le_of_not_ge h)
    rcases le_total (w 1) (w 2) with h'|h'
    · exact ⟨1, by norm_num [v,hd',min_eq_left h']⟩
    · exact ⟨2, by norm_num [v,hd',min_eq_right h']⟩
  obtain ⟨z,hz⟩ := hz
  let S : Finset (Equiv.Perm (Fin 3)) := Finset.univ.erase (permIndex z)
  let u (σ : Equiv.Perm (Fin 3)) := v (permListEquiv.symm σ)
  have hu (k) : u (permIndex k) = v k := by
    change v (permListEquiv.symm (permListEquiv k)) = v k
    simp
  have hsum (f : Equiv.Perm (Fin 3) → ℝ) (hzero : f (permIndex z)=0) :
      (∑ σ ∈ S, f σ) = ∑ k : Fin 6, f (permIndex k) := by
    rw [← sum_perms f]
    simpa [S,hzero] using Finset.sum_erase_add Finset.univ f (Finset.mem_univ (permIndex z))
  refine ⟨S,u,?_,fun σ _ => hv _,?_,?_⟩
  · norm_num [S,Fintype.card_perm,Nat.factorial]
  · rw [hsum u (by rwa [hu])]
    simpa only [hu] using hvs
  · intro i j
    rw [hsum (fun σ => if σ i=j then u σ else 0) (by simp [hu,hz])]
    simpa only [hu] using hval i j

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
