import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hermite's constant `γ_8^8 ≥ C`:
    existence of a full-rank lattice basis `B : Matrix (Fin 8) (Fin 8) ℝ` and shortest-vector norm squared `μ > 0`
    such that `C · (det B)^2 ≤ μ^8` and every nonzero integer vector `z` satisfies `μ ≤ ‖B z‖²`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (B : Matrix (Fin 8) (Fin 8) ℝ) (μ : ℝ),
    0 < μ ∧ B.det ≠ 0 ∧
    C * (B.det) ^ 2 ≤ μ ^ 8 ∧
    ∀ z : Fin 8 → ℤ, z ≠ 0 →
      μ ≤ ∑ i : Fin 8, (∑ j : Fin 8, B i j * (z j : ℝ)) ^ 2

end SharpBounds

namespace SharpBounds
private theorem root_lattice : ∃ B : Matrix (Fin 8) (Fin 8) ℝ,
    B.det^2 = 1 ∧ ∀ z : Fin 8 → ℤ, z ≠ 0 →
    (2:ℝ) ≤ ∑ i, (∑ j, B i j * (z j : ℝ))^2 := by
  classical
  let D : Fin 8 → ℝ := ![2, (3 / 2), (4 / 3), (5 / 4), (6 / 5), (7 / 6), (8 / 7), (1 / 8)]
  let U : Fin 8 → Fin 8 → ℝ := ![![1, (-1 / 2), 0, 0, 0, 0, 0, 0], ![0, 1, (-2 / 3), 0, 0, 0, 0, 0], ![0, 0, 1, (-3 / 4), 0, 0, 0, (-3 / 4)], ![0, 0, 0, 1, (-4 / 5), 0, 0, (-3 / 5)], ![0, 0, 0, 0, 1, (-5 / 6), 0, (-1 / 2)], ![0, 0, 0, 0, 0, 1, (-6 / 7), (-3 / 7)], ![0, 0, 0, 0, 0, 0, 1, (-3 / 8)], ![0, 0, 0, 0, 0, 0, 0, 1]]
  let B : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of (fun i j => Real.sqrt (D i)*U i j)
  have pos (i) : 0 ≤ D i := by fin_cases i <;> norm_num [D]
  have tri : B.IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact ((by decide : ¬ _) h).elim | norm_num [B,U]
  have diag (i) : B i i = Real.sqrt (D i) := by
    fin_cases i <;> simp [B,U]
  have detB : B.det ^ 2 = 1 := by
    rw [Matrix.det_of_isUpperTriangular tri, ← Finset.prod_pow]
    simp_rw [diag, Real.sq_sqrt (pos _)]
    norm_num [D,Fin.prod_univ_succ]
  refine ⟨B,detB,?_⟩
  intro z hn
  let x : Fin 8 → ℝ := fun i => z i
  have hx : x ≠ 0 := by
    intro h
    apply hn
    ext i
    exact_mod_cast (show (z i : ℝ) = 0 from congrFun h i)
  have hB : B.det ≠ 0 := by intro h; rw [h] at detB; norm_num at detB
  have hnB : B.mulVec x ≠ 0 := fun h => hx (B.mulVec_injective_of_det_ne_zero hB (h.trans B.mulVec_zero.symm))
  obtain ⟨i,hi⟩ : ∃ i, (B.mulVec x) i ≠ 0 := by
    by_contra! h
    exact hnB (funext h)
  have hp : 0 < ∑ i, ((B.mulVec x) i)^2 := lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun k _ => sq_nonneg ((B.mulVec x) k)) (Finset.mem_univ i))
  let q : ℤ := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 + z 6 ^ 2 + z 7 ^ 2 - (z 0 * z 1 + z 1 * z 2 + z 2 * z 3 + z 3 * z 4 + z 4 * z 5 + z 5 * z 6 + z 2 * z 7)
  have row (i) : ((B.mulVec x) i)^2 = D i*(∑ j, U i j*x j)^2 := by
    change (∑ j, (Real.sqrt (D i) * U i j) * x j)^2 = _
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt (pos i)]
  have form : (∑ i, ((B.mulVec x) i)^2) = 2*(q:ℝ) := by
    simp_rw [row]
    simp [D,U,x,q,Fin.sum_univ_succ] <;> ring
  have hq : (0:ℝ) < q := by linarith only [hp,form]
  have hiq : (1:ℤ) ≤ q := by exact Int.add_one_le_iff.mpr (by exact_mod_cast hq)
  change 2 ≤ ∑ i, ((B.mulVec x) i)^2
  rw [form]
  linarith only [show (1:ℝ) ≤ q by exact_mod_cast hiq]

theorem target_bound : target_pred (256) := by
  obtain ⟨B,h,m⟩ := root_lattice
  refine ⟨B,2,by norm_num,?_,?_,m⟩
  · intro h0; rw [h0] at h; norm_num at h
  · rw [h]; norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
