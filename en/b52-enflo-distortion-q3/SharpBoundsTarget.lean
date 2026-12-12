import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Function.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

namespace Enflo3347

def vertex (z : ℕ) (i : Fin 3) : Bool := z.testBit i

def energy {d : ℕ} (f : (Fin 3 → Bool) → Fin d → ℝ) (a b : Fin 3 → Bool) : ℝ :=
  ∑ k, (f b k-f a k)^2

theorem quadrilateral {d : ℕ} (f : (Fin 3 → Bool) → Fin d → ℝ) (a b a' b' : Fin 3 → Bool) :
    energy f a b' + energy f b a' ≤
      energy f a b + energy f a' b' + energy f a a' + energy f b b' := by
  simp only [energy, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by
    nlinarith [sq_nonneg (f a k + f b' k - f b k - f a' k)]

end Enflo3347

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under en/b52-enflo-distortion-q3/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Enflo's Euclidean Distortion of the `3`-Cube `Q_3`:
    if adjacent vertices satisfy `‖f(x) - f(y)‖ ≤ L` and antipodal pairs satisfy `‖f(x) - f(¬x)‖ ≥ 3`,
    then `C ≤ L` (exact `√3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (d : ℕ) (f : (Fin 3 → Bool) → Fin d → ℝ) (L : ℝ),
    0 < L →
    (∀ x : Fin 3 → Bool, ∀ i : Fin 3,
      (∑ k : Fin d, (f (Function.update x i (!x i)) k - f x k) ^ 2) ≤ L ^ 2) →
    (∀ x : Fin 3 → Bool,
      (3 : ℝ) ^ 2 ≤ ∑ k : Fin d, (f (fun i => !x i) k - f x k) ^ 2) →
    C ≤ L

theorem target_bound : target_pred (173205080756887729/100000000000000000) := by
  intro d f L hL hEdge hAnti
  let v := Enflo3347.vertex
  let E := Enflo3347.energy f
  have quad_3_0_0 := Enflo3347.quadrilateral f (v 0) (v 3) (v 4) (v 7)
  have quad_3_0_1 := Enflo3347.quadrilateral f (v 1) (v 2) (v 5) (v 6)
  have quad_2_0_0 := Enflo3347.quadrilateral f (v 0) (v 1) (v 2) (v 3)
  have quad_2_4_0 := Enflo3347.quadrilateral f (v 4) (v 5) (v 6) (v 7)
  have flip_0_1 : Function.update (v 0) (0 : Fin 3) (!(v 0) 0) = v 1 := by
    funext j
    fin_cases j <;> decide
  have edge_0_1 : E (v 0) (v 1) ≤ L^2 := by
    simpa only [E, Enflo3347.energy, flip_0_1] using hEdge (v 0) (0 : Fin 3)
  have flip_0_2 : Function.update (v 0) (1 : Fin 3) (!(v 0) 1) = v 2 := by
    funext j
    fin_cases j <;> decide
  have edge_0_2 : E (v 0) (v 2) ≤ L^2 := by
    simpa only [E, Enflo3347.energy, flip_0_2] using hEdge (v 0) (1 : Fin 3)
  have flip_0_4 : Function.update (v 0) (2 : Fin 3) (!(v 0) 2) = v 4 := by
    funext j
    fin_cases j <;> decide
  have edge_0_4 : E (v 0) (v 4) ≤ L^2 := by
    simpa only [E, Enflo3347.energy, flip_0_4] using hEdge (v 0) (2 : Fin 3)
  have flip_1_3 : Function.update (v 1) (1 : Fin 3) (!(v 1) 1) = v 3 := by
    funext j
    fin_cases j <;> decide
  have edge_1_3 : E (v 1) (v 3) ≤ L^2 := by
    simpa only [E, Enflo3347.energy, flip_1_3] using hEdge (v 1) (1 : Fin 3)
  have flip_1_5 : Function.update (v 1) (2 : Fin 3) (!(v 1) 2) = v 5 := by
    funext j
    fin_cases j <;> decide
  have edge_1_5 : E (v 1) (v 5) ≤ L^2 := by
    simpa only [E, Enflo3347.energy, flip_1_5] using hEdge (v 1) (2 : Fin 3)
  have flip_2_3 : Function.update (v 2) (0 : Fin 3) (!(v 2) 0) = v 3 := by
    funext j
    fin_cases j <;> decide
  have edge_2_3 : E (v 2) (v 3) ≤ L^2 := by
    simpa only [E, Enflo3347.energy, flip_2_3] using hEdge (v 2) (0 : Fin 3)
  have flip_2_6 : Function.update (v 2) (2 : Fin 3) (!(v 2) 2) = v 6 := by
    funext j
    fin_cases j <;> decide
  have edge_2_6 : E (v 2) (v 6) ≤ L^2 := by
    simpa only [E, Enflo3347.energy, flip_2_6] using hEdge (v 2) (2 : Fin 3)
  have flip_3_7 : Function.update (v 3) (2 : Fin 3) (!(v 3) 2) = v 7 := by
    funext j
    fin_cases j <;> decide
  have edge_3_7 : E (v 3) (v 7) ≤ L^2 := by
    simpa only [E, Enflo3347.energy, flip_3_7] using hEdge (v 3) (2 : Fin 3)
  have flip_4_5 : Function.update (v 4) (0 : Fin 3) (!(v 4) 0) = v 5 := by
    funext j
    fin_cases j <;> decide
  have edge_4_5 : E (v 4) (v 5) ≤ L^2 := by
    simpa only [E, Enflo3347.energy, flip_4_5] using hEdge (v 4) (0 : Fin 3)
  have flip_4_6 : Function.update (v 4) (1 : Fin 3) (!(v 4) 1) = v 6 := by
    funext j
    fin_cases j <;> decide
  have edge_4_6 : E (v 4) (v 6) ≤ L^2 := by
    simpa only [E, Enflo3347.energy, flip_4_6] using hEdge (v 4) (1 : Fin 3)
  have flip_5_7 : Function.update (v 5) (1 : Fin 3) (!(v 5) 1) = v 7 := by
    funext j
    fin_cases j <;> decide
  have edge_5_7 : E (v 5) (v 7) ≤ L^2 := by
    simpa only [E, Enflo3347.energy, flip_5_7] using hEdge (v 5) (1 : Fin 3)
  have flip_6_7 : Function.update (v 6) (0 : Fin 3) (!(v 6) 0) = v 7 := by
    funext j
    fin_cases j <;> decide
  have edge_6_7 : E (v 6) (v 7) ≤ L^2 := by
    simpa only [E, Enflo3347.energy, flip_6_7] using hEdge (v 6) (0 : Fin 3)
  have comp_0 : (fun i => !(v 0) i) = v 7 := by
    funext j
    fin_cases j <;> decide
  have anti_0 : (3 : ℝ)^2 ≤ E (v 0) (v 7) := by
    simpa only [E, Enflo3347.energy, comp_0] using hAnti (v 0)
  have comp_1 : (fun i => !(v 1) i) = v 6 := by
    funext j
    fin_cases j <;> decide
  have anti_1 : (3 : ℝ)^2 ≤ E (v 1) (v 6) := by
    simpa only [E, Enflo3347.energy, comp_1] using hAnti (v 1)
  have comp_2 : (fun i => !(v 2) i) = v 5 := by
    funext j
    fin_cases j <;> decide
  have anti_2 : (3 : ℝ)^2 ≤ E (v 2) (v 5) := by
    simpa only [E, Enflo3347.energy, comp_2] using hAnti (v 2)
  have comp_3 : (fun i => !(v 3) i) = v 4 := by
    funext j
    fin_cases j <;> decide
  have anti_3 : (3 : ℝ)^2 ≤ E (v 3) (v 4) := by
    simpa only [E, Enflo3347.energy, comp_3] using hAnti (v 3)
  have hsq : (3 : ℝ) ≤ L^2 := by
    linarith only [quad_3_0_0, quad_3_0_1, quad_2_0_0, quad_2_4_0, edge_0_1,
      edge_0_2, edge_0_4, edge_1_3, edge_1_5, edge_2_3,
      edge_2_6, edge_3_7, edge_4_5, edge_4_6, edge_5_7,
      edge_6_7, anti_0, anti_1, anti_2, anti_3]
  exact (sq_le_sq₀ (by norm_num) hL.le).mp (le_trans (by norm_num) hsq)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
