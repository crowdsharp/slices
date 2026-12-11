/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Shapley3playerGloveLeftShareBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Shapley3playerGloveLeftShareBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sh/shapley-3player-glove-left-share/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 3-Player Glove Market (1 Left-Glove Owner vs. 2 Right-Glove Owners) Exact Shapley Value of Left Owner (C = 2/3) (`shapley-3player-glove-left-share`):
    Exact Shapley value C = 2/3 of the scarce Left-glove player in the 3-player glove game. -/
def Shapley3playerGloveLeftShareBound (C : ℝ) : Prop :=
  C ≤ (2 / 3 : ℝ) ∧
  let v : Finset (Fin 3) → ℝ := fun S => if ((0 : Fin 3) ∈ S ∧ ((1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S)) then 1 else 0
  C ≤ (1 / 6 : ℝ) * ∑ π : Equiv.Perm (Fin 3),
    let pre := Finset.univ.filter (fun j : Fin 3 => π j < π 0)
    v (insert 0 pre) - v pre

private theorem rank_counts (r : Fin 3) :
    (∑ π : Equiv.Perm (Fin 3), if π 0=r then (1:ℝ) else 0)=2 := by
  let f (r : Fin 3) := ∑ π : Equiv.Perm (Fin 3), if π 0=r then (1:ℝ) else 0
  have he (r s : Fin 3) : f r=f s := by
    let t := Equiv.swap r s
    let e : Equiv.Perm (Fin 3) ≃ Equiv.Perm (Fin 3) :=
      ⟨fun π => π.trans t,fun π => π.trans t.symm,
        fun π => by ext i; simp [t],fun π => by ext i; simp [t]⟩
    apply Fintype.sum_equiv e
    intro π
    change (if π 0=r then (1:ℝ) else 0) = if t (π 0)=s then 1 else 0
    have hp : t (π 0)=s ↔ π 0=r := by
      rw [← show t r=s by simp [t]]
      exact t.injective.eq_iff
    simp only [hp]
  have hsum : (∑ r : Fin 3, f r)=6 := by
    unfold f
    rw [Finset.sum_comm]
    norm_num [Fintype.card_perm,Nat.factorial]
  rw [Fin.sum_univ_three,he 0 r,he 1 r,he 2 r] at hsum
  change f r=2
  linarith only [hsum]
theorem target_bound : Shapley3playerGloveLeftShareBound (2/3) := by
  refine ⟨le_rfl,?_⟩
  let v (S : Finset (Fin 3)) : ℝ := if (0:Fin 3)∈S ∧ ((1:Fin 3)∈S ∨ (2:Fin 3)∈S) then 1 else 0
  let A (π : Equiv.Perm (Fin 3)) := Finset.univ.filter (fun j => π j<π 0)
  change 2/3 ≤ (1/6:ℝ)*∑ π, (v (insert 0 (A π))-v (A π))
  have h (π : Equiv.Perm (Fin 3)) : v (insert 0 (A π))-v (A π) =
      1-(if π 0=0 then (1:ℝ) else 0) := by
    have hpre : (0:Fin 3)∉A π := by simp [A]
    have hV : v (A π)=0 := by simp [v,hpre]
    by_cases h : π 0=0
    · rw [hV]
      simp [v,A,h]
    · let i := π.symm 0
      have hii : i≠0 := by
        intro hi
        have hπ : π i=0 := π.apply_symm_apply 0
        exact h (hi ▸ hπ)
      have hir : π i<π 0 := by
        have hπ : π i=0 := π.apply_symm_apply 0
        rw [hπ]
        exact Fin.pos_iff_ne_zero.mpr h
      have hmem : i∈A π := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hir⟩
      have hsplit : i=1 ∨ i=2 := by
        have := i.isLt
        have hn : i.val≠0 := fun he => hii (Fin.ext he)
        have hh : i.val=1 ∨ i.val=2 := by omega
        exact hh.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
      have hwin : (1:Fin 3)∈A π ∨ (2:Fin 3)∈A π := hsplit.elim (fun h => Or.inl (h ▸ hmem)) (fun h => Or.inr (h ▸ hmem))
      simp [v,hV,h,hwin]
  simp_rw [h,Finset.sum_sub_distrib,rank_counts 0]
  norm_num [Fintype.card_perm,Nat.factorial]
theorem coefficient_ceiling (C : ℝ) (h : Shapley3playerGloveLeftShareBound C) : C ≤ 2/3 := h.1
#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
