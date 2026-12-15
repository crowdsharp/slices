/- CrowdSharp Record #49338 | b49-packing-d8-density-lower = 0.25367 (2536695077/10000000000) (exact: 2536695077/10000000000)
   Contributor: albenweeks (golfer)
   Offsite credit: N/A | Source: N/A
   Reference: https://github.com/crowdsharp/slices/tree/main/pa/b49-packing-d8-density-lower
   SHA-256: fcb5ec240f422c46ad53256eedf12919ceee11234c30db0950a54b7405b7eb91
-/

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Analysis.Real.Pi.Bounds

namespace SharpBounds

/-- Airtight Mathlib-bound spec for lattice sphere-packing density `Δ_8 ≥ C`:
    existence of a full-rank lattice `B` in `ℝ^8` with minimum nonzero norm squared `≥ 4 r²`
    whose packing density `(Real.pi ^ 4 / 24) · r^8 / |det B|` is at least `C`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (B : Matrix (Fin 8) (Fin 8) ℝ) (r : ℝ),
    0 < r ∧ B.det ≠ 0 ∧
    C * |B.det| ≤ (Real.pi ^ 4 / 24) * r ^ 8 ∧
    ∀ z : Fin 8 → ℤ, z ≠ 0 →
      4 * r ^ 2 ≤ ∑ i : Fin 8, (∑ j : Fin 8, B i j * (z j : ℝ)) ^ 2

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

theorem target_bound : target_pred (25366950790104801363/100000000000000000000) := by
  obtain ⟨B,hB,minimum⟩ := root_lattice
  have hn : B.det ≠ 0 := by intro h; rw [h] at hB; norm_num at hB
  let r := Real.sqrt 2 / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2 : r^2 = 1/2 := by dsimp [r]; rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨B,r,hr,hn,?_,?_⟩
  · have hp : (3.14159265358979323846:ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d20]
    have hd : |B.det| = 1 := by
      exact (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).mp (by rw [sq_abs,hB]; norm_num)
    rw [hd]
    have hrn : r^8 = (1/2:ℝ)^4 := by rw [show 8 = 2*4 by decide, pow_mul, hr2]
    rw [hrn]
    have bound := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14159265358979323846) hp 4
    linarith only [bound]
  · intro z hz
    rw [hr2]
    exact le_trans (by norm_num) (minimum z hz)
end SharpBounds

#print axioms SharpBounds.target_bound
