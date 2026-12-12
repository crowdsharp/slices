import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Function.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

namespace Enflo4347

def vertex (z : ℕ) (i : Fin 4) : Bool := z.testBit i

def energy {d : ℕ} (f : (Fin 4 → Bool) → Fin d → ℝ) (a b : Fin 4 → Bool) : ℝ :=
  ∑ k, (f b k-f a k)^2

theorem quadrilateral {d : ℕ} (f : (Fin 4 → Bool) → Fin d → ℝ) (a b a' b' : Fin 4 → Bool) :
    energy f a b' + energy f b a' ≤
      energy f a b + energy f a' b' + energy f a a' + energy f b b' := by
  simp only [energy, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by
    nlinarith [sq_nonneg (f a k + f b' k - f b k - f a' k)]

end Enflo4347

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under en/b52-enflo-distortion-q4/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Enflo's Euclidean Distortion of the `4`-Cube `Q_4`:
    if adjacent vertices satisfy `‖f(x) - f(y)‖ ≤ L` and antipodal pairs satisfy `‖f(x) - f(¬x)‖ ≥ 4`,
    then `C ≤ L` (exact `√4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (d : ℕ) (f : (Fin 4 → Bool) → Fin d → ℝ) (L : ℝ),
    0 < L →
    (∀ x : Fin 4 → Bool, ∀ i : Fin 4,
      (∑ k : Fin d, (f (Function.update x i (!x i)) k - f x k) ^ 2) ≤ L ^ 2) →
    (∀ x : Fin 4 → Bool,
      (4 : ℝ) ^ 2 ≤ ∑ k : Fin d, (f (fun i => !x i) k - f x k) ^ 2) →
    C ≤ L

theorem target_bound : target_pred (2) := by
  intro d f L hL hEdge hAnti
  let v := Enflo4347.vertex
  let E := Enflo4347.energy f
  have quad_4_0_0 := Enflo4347.quadrilateral f (v 0) (v 7) (v 8) (v 15)
  have quad_4_0_1 := Enflo4347.quadrilateral f (v 1) (v 6) (v 9) (v 14)
  have quad_4_0_2 := Enflo4347.quadrilateral f (v 2) (v 5) (v 10) (v 13)
  have quad_4_0_3 := Enflo4347.quadrilateral f (v 3) (v 4) (v 11) (v 12)
  have quad_3_0_0 := Enflo4347.quadrilateral f (v 0) (v 3) (v 4) (v 7)
  have quad_3_0_1 := Enflo4347.quadrilateral f (v 1) (v 2) (v 5) (v 6)
  have quad_2_0_0 := Enflo4347.quadrilateral f (v 0) (v 1) (v 2) (v 3)
  have quad_2_4_0 := Enflo4347.quadrilateral f (v 4) (v 5) (v 6) (v 7)
  have quad_3_8_0 := Enflo4347.quadrilateral f (v 8) (v 11) (v 12) (v 15)
  have quad_3_8_1 := Enflo4347.quadrilateral f (v 9) (v 10) (v 13) (v 14)
  have quad_2_8_0 := Enflo4347.quadrilateral f (v 8) (v 9) (v 10) (v 11)
  have quad_2_12_0 := Enflo4347.quadrilateral f (v 12) (v 13) (v 14) (v 15)
  have flip_0_1 : Function.update (v 0) (0 : Fin 4) (!(v 0) 0) = v 1 := by
    funext j
    fin_cases j <;> decide
  have edge_0_1 : E (v 0) (v 1) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_0_1] using hEdge (v 0) (0 : Fin 4)
  have flip_0_2 : Function.update (v 0) (1 : Fin 4) (!(v 0) 1) = v 2 := by
    funext j
    fin_cases j <;> decide
  have edge_0_2 : E (v 0) (v 2) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_0_2] using hEdge (v 0) (1 : Fin 4)
  have flip_0_4 : Function.update (v 0) (2 : Fin 4) (!(v 0) 2) = v 4 := by
    funext j
    fin_cases j <;> decide
  have edge_0_4 : E (v 0) (v 4) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_0_4] using hEdge (v 0) (2 : Fin 4)
  have flip_0_8 : Function.update (v 0) (3 : Fin 4) (!(v 0) 3) = v 8 := by
    funext j
    fin_cases j <;> decide
  have edge_0_8 : E (v 0) (v 8) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_0_8] using hEdge (v 0) (3 : Fin 4)
  have flip_1_3 : Function.update (v 1) (1 : Fin 4) (!(v 1) 1) = v 3 := by
    funext j
    fin_cases j <;> decide
  have edge_1_3 : E (v 1) (v 3) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_1_3] using hEdge (v 1) (1 : Fin 4)
  have flip_1_5 : Function.update (v 1) (2 : Fin 4) (!(v 1) 2) = v 5 := by
    funext j
    fin_cases j <;> decide
  have edge_1_5 : E (v 1) (v 5) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_1_5] using hEdge (v 1) (2 : Fin 4)
  have flip_1_9 : Function.update (v 1) (3 : Fin 4) (!(v 1) 3) = v 9 := by
    funext j
    fin_cases j <;> decide
  have edge_1_9 : E (v 1) (v 9) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_1_9] using hEdge (v 1) (3 : Fin 4)
  have flip_2_3 : Function.update (v 2) (0 : Fin 4) (!(v 2) 0) = v 3 := by
    funext j
    fin_cases j <;> decide
  have edge_2_3 : E (v 2) (v 3) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_2_3] using hEdge (v 2) (0 : Fin 4)
  have flip_2_6 : Function.update (v 2) (2 : Fin 4) (!(v 2) 2) = v 6 := by
    funext j
    fin_cases j <;> decide
  have edge_2_6 : E (v 2) (v 6) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_2_6] using hEdge (v 2) (2 : Fin 4)
  have flip_2_10 : Function.update (v 2) (3 : Fin 4) (!(v 2) 3) = v 10 := by
    funext j
    fin_cases j <;> decide
  have edge_2_10 : E (v 2) (v 10) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_2_10] using hEdge (v 2) (3 : Fin 4)
  have flip_3_7 : Function.update (v 3) (2 : Fin 4) (!(v 3) 2) = v 7 := by
    funext j
    fin_cases j <;> decide
  have edge_3_7 : E (v 3) (v 7) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_3_7] using hEdge (v 3) (2 : Fin 4)
  have flip_3_11 : Function.update (v 3) (3 : Fin 4) (!(v 3) 3) = v 11 := by
    funext j
    fin_cases j <;> decide
  have edge_3_11 : E (v 3) (v 11) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_3_11] using hEdge (v 3) (3 : Fin 4)
  have flip_4_5 : Function.update (v 4) (0 : Fin 4) (!(v 4) 0) = v 5 := by
    funext j
    fin_cases j <;> decide
  have edge_4_5 : E (v 4) (v 5) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_4_5] using hEdge (v 4) (0 : Fin 4)
  have flip_4_6 : Function.update (v 4) (1 : Fin 4) (!(v 4) 1) = v 6 := by
    funext j
    fin_cases j <;> decide
  have edge_4_6 : E (v 4) (v 6) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_4_6] using hEdge (v 4) (1 : Fin 4)
  have flip_4_12 : Function.update (v 4) (3 : Fin 4) (!(v 4) 3) = v 12 := by
    funext j
    fin_cases j <;> decide
  have edge_4_12 : E (v 4) (v 12) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_4_12] using hEdge (v 4) (3 : Fin 4)
  have flip_5_7 : Function.update (v 5) (1 : Fin 4) (!(v 5) 1) = v 7 := by
    funext j
    fin_cases j <;> decide
  have edge_5_7 : E (v 5) (v 7) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_5_7] using hEdge (v 5) (1 : Fin 4)
  have flip_5_13 : Function.update (v 5) (3 : Fin 4) (!(v 5) 3) = v 13 := by
    funext j
    fin_cases j <;> decide
  have edge_5_13 : E (v 5) (v 13) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_5_13] using hEdge (v 5) (3 : Fin 4)
  have flip_6_7 : Function.update (v 6) (0 : Fin 4) (!(v 6) 0) = v 7 := by
    funext j
    fin_cases j <;> decide
  have edge_6_7 : E (v 6) (v 7) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_6_7] using hEdge (v 6) (0 : Fin 4)
  have flip_6_14 : Function.update (v 6) (3 : Fin 4) (!(v 6) 3) = v 14 := by
    funext j
    fin_cases j <;> decide
  have edge_6_14 : E (v 6) (v 14) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_6_14] using hEdge (v 6) (3 : Fin 4)
  have flip_7_15 : Function.update (v 7) (3 : Fin 4) (!(v 7) 3) = v 15 := by
    funext j
    fin_cases j <;> decide
  have edge_7_15 : E (v 7) (v 15) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_7_15] using hEdge (v 7) (3 : Fin 4)
  have flip_8_9 : Function.update (v 8) (0 : Fin 4) (!(v 8) 0) = v 9 := by
    funext j
    fin_cases j <;> decide
  have edge_8_9 : E (v 8) (v 9) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_8_9] using hEdge (v 8) (0 : Fin 4)
  have flip_8_10 : Function.update (v 8) (1 : Fin 4) (!(v 8) 1) = v 10 := by
    funext j
    fin_cases j <;> decide
  have edge_8_10 : E (v 8) (v 10) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_8_10] using hEdge (v 8) (1 : Fin 4)
  have flip_8_12 : Function.update (v 8) (2 : Fin 4) (!(v 8) 2) = v 12 := by
    funext j
    fin_cases j <;> decide
  have edge_8_12 : E (v 8) (v 12) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_8_12] using hEdge (v 8) (2 : Fin 4)
  have flip_9_11 : Function.update (v 9) (1 : Fin 4) (!(v 9) 1) = v 11 := by
    funext j
    fin_cases j <;> decide
  have edge_9_11 : E (v 9) (v 11) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_9_11] using hEdge (v 9) (1 : Fin 4)
  have flip_9_13 : Function.update (v 9) (2 : Fin 4) (!(v 9) 2) = v 13 := by
    funext j
    fin_cases j <;> decide
  have edge_9_13 : E (v 9) (v 13) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_9_13] using hEdge (v 9) (2 : Fin 4)
  have flip_10_11 : Function.update (v 10) (0 : Fin 4) (!(v 10) 0) = v 11 := by
    funext j
    fin_cases j <;> decide
  have edge_10_11 : E (v 10) (v 11) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_10_11] using hEdge (v 10) (0 : Fin 4)
  have flip_10_14 : Function.update (v 10) (2 : Fin 4) (!(v 10) 2) = v 14 := by
    funext j
    fin_cases j <;> decide
  have edge_10_14 : E (v 10) (v 14) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_10_14] using hEdge (v 10) (2 : Fin 4)
  have flip_11_15 : Function.update (v 11) (2 : Fin 4) (!(v 11) 2) = v 15 := by
    funext j
    fin_cases j <;> decide
  have edge_11_15 : E (v 11) (v 15) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_11_15] using hEdge (v 11) (2 : Fin 4)
  have flip_12_13 : Function.update (v 12) (0 : Fin 4) (!(v 12) 0) = v 13 := by
    funext j
    fin_cases j <;> decide
  have edge_12_13 : E (v 12) (v 13) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_12_13] using hEdge (v 12) (0 : Fin 4)
  have flip_12_14 : Function.update (v 12) (1 : Fin 4) (!(v 12) 1) = v 14 := by
    funext j
    fin_cases j <;> decide
  have edge_12_14 : E (v 12) (v 14) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_12_14] using hEdge (v 12) (1 : Fin 4)
  have flip_13_15 : Function.update (v 13) (1 : Fin 4) (!(v 13) 1) = v 15 := by
    funext j
    fin_cases j <;> decide
  have edge_13_15 : E (v 13) (v 15) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_13_15] using hEdge (v 13) (1 : Fin 4)
  have flip_14_15 : Function.update (v 14) (0 : Fin 4) (!(v 14) 0) = v 15 := by
    funext j
    fin_cases j <;> decide
  have edge_14_15 : E (v 14) (v 15) ≤ L^2 := by
    simpa only [E, Enflo4347.energy, flip_14_15] using hEdge (v 14) (0 : Fin 4)
  have comp_0 : (fun i => !(v 0) i) = v 15 := by
    funext j
    fin_cases j <;> decide
  have anti_0 : (4 : ℝ)^2 ≤ E (v 0) (v 15) := by
    simpa only [E, Enflo4347.energy, comp_0] using hAnti (v 0)
  have comp_1 : (fun i => !(v 1) i) = v 14 := by
    funext j
    fin_cases j <;> decide
  have anti_1 : (4 : ℝ)^2 ≤ E (v 1) (v 14) := by
    simpa only [E, Enflo4347.energy, comp_1] using hAnti (v 1)
  have comp_2 : (fun i => !(v 2) i) = v 13 := by
    funext j
    fin_cases j <;> decide
  have anti_2 : (4 : ℝ)^2 ≤ E (v 2) (v 13) := by
    simpa only [E, Enflo4347.energy, comp_2] using hAnti (v 2)
  have comp_3 : (fun i => !(v 3) i) = v 12 := by
    funext j
    fin_cases j <;> decide
  have anti_3 : (4 : ℝ)^2 ≤ E (v 3) (v 12) := by
    simpa only [E, Enflo4347.energy, comp_3] using hAnti (v 3)
  have comp_4 : (fun i => !(v 4) i) = v 11 := by
    funext j
    fin_cases j <;> decide
  have anti_4 : (4 : ℝ)^2 ≤ E (v 4) (v 11) := by
    simpa only [E, Enflo4347.energy, comp_4] using hAnti (v 4)
  have comp_5 : (fun i => !(v 5) i) = v 10 := by
    funext j
    fin_cases j <;> decide
  have anti_5 : (4 : ℝ)^2 ≤ E (v 5) (v 10) := by
    simpa only [E, Enflo4347.energy, comp_5] using hAnti (v 5)
  have comp_6 : (fun i => !(v 6) i) = v 9 := by
    funext j
    fin_cases j <;> decide
  have anti_6 : (4 : ℝ)^2 ≤ E (v 6) (v 9) := by
    simpa only [E, Enflo4347.energy, comp_6] using hAnti (v 6)
  have comp_7 : (fun i => !(v 7) i) = v 8 := by
    funext j
    fin_cases j <;> decide
  have anti_7 : (4 : ℝ)^2 ≤ E (v 7) (v 8) := by
    simpa only [E, Enflo4347.energy, comp_7] using hAnti (v 7)
  have hsq : (4 : ℝ) ≤ L^2 := by
    linarith only [quad_4_0_0, quad_4_0_1, quad_4_0_2, quad_4_0_3, quad_3_0_0,
      quad_3_0_1, quad_2_0_0, quad_2_4_0, quad_3_8_0, quad_3_8_1,
      quad_2_8_0, quad_2_12_0, edge_0_1, edge_0_2, edge_0_4,
      edge_0_8, edge_1_3, edge_1_5, edge_1_9, edge_2_3,
      edge_2_6, edge_2_10, edge_3_7, edge_3_11, edge_4_5,
      edge_4_6, edge_4_12, edge_5_7, edge_5_13, edge_6_7,
      edge_6_14, edge_7_15, edge_8_9, edge_8_10, edge_8_12,
      edge_9_11, edge_9_13, edge_10_11, edge_10_14, edge_11_15,
      edge_12_13, edge_12_14, edge_13_15, edge_14_15, anti_0,
      anti_1, anti_2, anti_3, anti_4, anti_5,
      anti_6, anti_7]
  exact (sq_le_sq₀ (by norm_num) hL.le).mp (le_trans (by norm_num) hsq)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
