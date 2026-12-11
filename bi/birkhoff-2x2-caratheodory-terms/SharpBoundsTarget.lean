/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Birkhoff2x2CaratheodoryTermsBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Birkhoff2x2CaratheodoryTermsBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/birkhoff-2x2-caratheodory-terms/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 2×2 Doubly Stochastic Exact Permutation Support Count (K ≤ C Permutations) (`birkhoff-2x2-caratheodory-terms`):
    Exact sharp Caratheodory permutation count C = 2 for 2x2 doubly stochastic matrices. -/
def Birkhoff2x2CaratheodoryTermsBound (C : ℝ) : Prop :=
  ∀ (M : Fin 2 → Fin 2 → ℝ),
    (∀ i j : Fin 2, 0 ≤ M i j) →
    (∀ i : Fin 2, ∑ j : Fin 2, M i j = 1) →
    (∀ j : Fin 2, ∑ i : Fin 2, M i j = 1) →
    ∃ (K : ℕ) (w : Fin K → ℝ) (σ : Fin K → Equiv.Perm (Fin 2)),
      (K : ℝ) ≤ C ∧
      (∀ r : Fin K, 0 ≤ w r) ∧
      (∑ r : Fin K, w r = 1) ∧
      (∀ i j : Fin 2, M i j = ∑ r : Fin K, w r * (if σ r i = j then 1 else 0))

theorem target_bound : Birkhoff2x2CaratheodoryTermsBound 2 := by
  intro M hM hR hC
  let w (r : Fin 2) : ℝ := if r = 0 then M 0 0 else 1-M 0 0
  let σ (r : Fin 2) : Equiv.Perm (Fin 2) := if r = 0 then Equiv.refl _ else Equiv.swap 0 1
  have r₀ := hR 0
  have r₁ := hR 1
  have c₀ := hC 0
  simp only [Fin.sum_univ_two] at r₀ r₁ c₀
  have h₀ : 0 ≤ 1-M 0 0 := by linarith [hM 0 1]
  refine ⟨2,w,σ,le_rfl,?_,?_,?_⟩
  · intro r
    by_cases hr : r = 0
    · simpa [w, hr] using hM 0 0
    · simpa [w, hr] using h₀
  · simp [Fin.sum_univ_two,w]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_two,w,σ,Equiv.swap_apply_def] <;> linarith

theorem coefficient_floor (C : ℝ) (h : Birkhoff2x2CaratheodoryTermsBound C) : 2 ≤ C := by
  by_contra! hc
  obtain ⟨K,w,σ,hK,_,hw,hM⟩ := h (fun _ _ => 1/2)
    (fun _ _ => by norm_num) (fun _ => by norm_num [Fin.sum_univ_two])
    (fun _ => by norm_num [Fin.sum_univ_two])
  have hKl : K < 2 := by exact_mod_cast (show (K:ℝ)<2 from hK.trans_lt hc)
  rcases (show K=0 ∨ K=1 by omega) with he | he
  · subst K
    simp at hw
  · subst K
    have hW : w 0 = 1 := by simpa only [Fin.sum_univ_one] using hw
    have hM00 := hM 0 0
    rw [Fin.sum_univ_one, hW, one_mul] at hM00
    split at hM00 <;> norm_num at hM00

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
