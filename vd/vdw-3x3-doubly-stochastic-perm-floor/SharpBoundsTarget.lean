/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Vdw3x3DoublyStochasticPermFloorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Vdw3x3DoublyStochasticPermFloorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/vdw-3x3-doubly-stochastic-perm-floor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 3×3 Doubly Stochastic Matrix Van der Waerden Permanent Floor (perm(M) ≥ C = 2/9) (`vdw-3x3-doubly-stochastic-perm-floor`):
    Exact sharp minimum permanent C = 2/9 over all 3x3 doubly stochastic matrices. -/
def Vdw3x3DoublyStochasticPermFloorBound (C : ℝ) : Prop :=
  ∀ M : Fin 3 → Fin 3 → ℝ,
    (∀ i j : Fin 3, 0 ≤ M i j) →
    (∀ i : Fin 3, ∑ j : Fin 3, M i j = 1) →
    (∀ j : Fin 3, ∑ i : Fin 3, M i j = 1) →
    C ≤ ∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, M i (σ i)

private def permThree (i : Fin 6) : Equiv.Perm (Fin 3) :=
  match i.val with
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  | 4 => (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  | _ => Equiv.swap 0 2

private theorem permThree_inj : Function.Injective permThree := by
  unfold Function.Injective
  decide +kernel

private theorem permanent_three (M : Fin 3 → Fin 3 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, M i (σ i)) =
      M 0 0*M 1 1*M 2 2 + M 0 0*M 1 2*M 2 1 + M 0 1*M 1 0*M 2 2 +
      M 0 2*M 1 0*M 2 1 + M 0 1*M 1 2*M 2 0 + M 0 2*M 1 1*M 2 0 := by
  let e := Equiv.ofBijective permThree
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨permThree_inj, by norm_num [Fintype.card_perm, Nat.factorial]⟩)
  have h := (Fintype.sum_equiv e (fun j => ∏ i, M i (permThree j i))
    (fun σ : Equiv.Perm (Fin 3) => ∏ i, M i (σ i)) (fun _ => rfl)).symm
  rw [h]
  norm_num [permThree, Fin.sum_univ_succ, Fin.prod_univ_three, Equiv.swap_apply_def, Fin.succ]
  <;> ring

private noncomputable def columnEnergy (x y z : ℝ) : ℝ := (x^2+y^2+z^2)/2+2*x*y*z

private theorem column_core (x y z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1/2)
    (h : x+y+z=1) : (13/54 : ℝ) ≤ columnEnergy x y z := by
  have he : 108 * (columnEnergy x y z - 13/54) =
      (3*z-1)^2*(6*z+1)+27*(1-2*z)*(x-y)^2 := by
    have hx : x=1-y-z := by linarith
    rw [hx]
    unfold columnEnergy
    ring
  have h1 : 0 ≤ (3*z-1)^2*(6*z+1) := mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ 27*(1-2*z)*(x-y)^2 :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  linarith

private theorem column_floor (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x+y+z=1) : (13/54 : ℝ) ≤ columnEnergy x y z := by
  by_cases hz' : z ≤ 1/2
  · exact column_core x y z hz hz' h
  · have he := column_core y z x hx (by linarith) (by linarith)
    convert he using 1
    unfold columnEnergy
    ring

theorem coefficient_ceiling {C : ℝ} (h : Vdw3x3DoublyStochasticPermFloorBound C) : C ≤ 2/9 := by
  have h' := h (fun _ _ => (1:ℝ)/3) (by norm_num)
    (by intro i; norm_num [Fin.sum_univ_three]) (by intro j; norm_num [Fin.sum_univ_three])
  norm_num [Fintype.card_perm, Nat.factorial] at h' ⊢
  exact h'

theorem target_bound : Vdw3x3DoublyStochasticPermFloorBound (2/9) := by
  intro M hn hr hc
  have r0 := hr 0
  have r1 := hr 1
  have r2 := hr 2
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  simp only [Fin.sum_univ_three] at r0 r1 r2 c0 c1 c2
  have e02 : M 0 2 = 1-M 0 0-M 0 1 := by linarith
  have e12 : M 1 2 = 1-M 1 0-M 1 1 := by linarith
  have e20 : M 2 0 = 1-M 0 0-M 1 0 := by linarith
  have e21 : M 2 1 = 1-M 0 1-M 1 1 := by linarith
  have e22 : M 2 2 = M 0 0+M 0 1+M 1 0+M 1 1-1 := by linarith
  have hrepr : (∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, M i (σ i)) =
      (∑ j : Fin 3, columnEnergy (M 0 j) (M 1 j) (M 2 j)) - 1/2 := by
    rw [permanent_three, Fin.sum_univ_three]
    simp only [columnEnergy, e02, e12, e20, e21, e22]
    ring
  have h0 := column_floor _ _ _ (hn 0 0) (hn 1 0) (hn 2 0) c0
  have h1 := column_floor _ _ _ (hn 0 1) (hn 1 1) (hn 2 1) c1
  have h2 := column_floor _ _ _ (hn 0 2) (hn 1 2) (hn 2 2) c2
  rw [hrepr, Fin.sum_univ_three]
  linarith

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
