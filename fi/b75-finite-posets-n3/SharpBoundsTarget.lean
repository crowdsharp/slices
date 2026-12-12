import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Number of unlabeled posets on 3 elements (OEIS A000112): `5 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let canon := (Finset.univ : Finset (Fin 3 → Fin 3 → Bool)).filter
    (fun R => (∀ i, R i i = true) ∧ (∀ i j, R i j = true → i ≤ j) ∧ (∀ i j k, R i j = true → R j k = true → R i k = true))
  ∃ Q ⊆ canon, Q.card = 5 ∧ C ≤ (Q.card : ℝ) ∧
    ∀ P ∈ canon, ∃ σ : Equiv.Perm (Fin 3), (fun i j => P (σ i) (σ j)) ∈ Q

end SharpBounds

namespace SharpBounds

private def rel (r01 r02 r12 : Bool) (i j : Fin 3) : Bool :=
  if i=j then true else
  if i=0 then (if j=1 then r01 else r02) else
  if i=1 ∧ j=2 then r12 else false

private def exemplars : Finset (Fin 3 → Fin 3 → Bool) :=
  {rel false false false, rel true false false, rel true true false, rel false true true, rel true true true}


private theorem determined (P : Fin 3 → Fin 3 → Bool)
    (hr : ∀ i,P i i=true) (hu : ∀ i j,P i j=true → i≤j) :
    P=rel (P 0 1) (P 0 2) (P 1 2) := by
  have hb (i j : Fin 3) (h : j<i) : P i j=false := by
    cases he : P i j
    · rfl
    · exact False.elim ((not_le_of_gt h) (hu _ _ he))
  funext i j
  fin_cases i <;> fin_cases j <;> simp [rel,hr,hb]

theorem target_bound : target_pred (5) := by
  unfold target_pred
  refine ⟨exemplars,?_,?_,?_,?_⟩
  · intro R hR
    simp only [exemplars,Finset.mem_insert,Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by decide⟩
  · decide
  · have h : exemplars.card=5 := by decide
    rw [h]
    norm_num
  · intro P hP
    obtain ⟨_,hr,hu,ht⟩ := Finset.mem_filter.mp hP
    have he := determined P hr hu
    cases h01 : P 0 1 <;> cases h02 : P 0 2 <;> cases h12 : P 1 2
    · let σ : Equiv.Perm (Fin 3) := Equiv.refl _
      refine ⟨σ,?_⟩
      have hcase : (fun i j => (rel false false false) (σ i) (σ j)) = rel false false false := by
        funext i j
        fin_cases i <;> fin_cases j <;> decide
      rw [show P = rel false false false by simpa only [h01,h02,h12] using he,hcase]
      simp [exemplars]
    · let σ : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
      refine ⟨σ,?_⟩
      have hcase : (fun i j => (rel false false true) (σ i) (σ j)) = rel true false false := by
        funext i j
        fin_cases i <;> fin_cases j <;> decide
      rw [show P = rel false false true by simpa only [h01,h02,h12] using he,hcase]
      simp [exemplars]
    · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      refine ⟨σ,?_⟩
      have hcase : (fun i j => (rel false true false) (σ i) (σ j)) = rel true false false := by
        funext i j
        fin_cases i <;> fin_cases j <;> decide
      rw [show P = rel false true false by simpa only [h01,h02,h12] using he,hcase]
      simp [exemplars]
    · let σ : Equiv.Perm (Fin 3) := Equiv.refl _
      refine ⟨σ,?_⟩
      have hcase : (fun i j => (rel false true true) (σ i) (σ j)) = rel false true true := by
        funext i j
        fin_cases i <;> fin_cases j <;> decide
      rw [show P = rel false true true by simpa only [h01,h02,h12] using he,hcase]
      simp [exemplars]
    · let σ : Equiv.Perm (Fin 3) := Equiv.refl _
      refine ⟨σ,?_⟩
      have hcase : (fun i j => (rel true false false) (σ i) (σ j)) = rel true false false := by
        funext i j
        fin_cases i <;> fin_cases j <;> decide
      rw [show P = rel true false false by simpa only [h01,h02,h12] using he,hcase]
      simp [exemplars]
    · have hh := ht 0 1 2 h01 h12
      rw [h02] at hh
      contradiction
    · let σ : Equiv.Perm (Fin 3) := Equiv.refl _
      refine ⟨σ,?_⟩
      have hcase : (fun i j => (rel true true false) (σ i) (σ j)) = rel true true false := by
        funext i j
        fin_cases i <;> fin_cases j <;> decide
      rw [show P = rel true true false by simpa only [h01,h02,h12] using he,hcase]
      simp [exemplars]
    · let σ : Equiv.Perm (Fin 3) := Equiv.refl _
      refine ⟨σ,?_⟩
      have hcase : (fun i j => (rel true true true) (σ i) (σ j)) = rel true true true := by
        funext i j
        fin_cases i <;> fin_cases j <;> decide
      rw [show P = rel true true true by simpa only [h01,h02,h12] using he,hcase]
      simp [exemplars]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
