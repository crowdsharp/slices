/- CrowdSharp Record #49469 | b49-packing-d2-density-lower = 0.90690 (9068996817/10000000000) (exact: 9068996817/10000000000)
   Contributor: albenweeks (golfer)
   Offsite credit: N/A | Source: N/A
   Reference: https://github.com/crowdsharp/slices/tree/main/pa/b49-packing-d2-density-lower
   SHA-256: 94de5a6473103e5f8a2517d54a4897107202daa6c92fa2ce7697e2f1a05c575f
-/

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Analysis.Real.Pi.Bounds

namespace SharpBounds

/-- Airtight Mathlib-bound spec for lattice sphere-packing density `Δ_2 ≥ C`:
    existence of a full-rank lattice `B` in `ℝ^2` with minimum nonzero norm squared `≥ 4 r²`
    whose packing density `(Real.pi) · r^2 / |det B|` is at least `C`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ),
    0 < r ∧ B.det ≠ 0 ∧
    C * |B.det| ≤ (Real.pi) * r ^ 2 ∧
    ∀ z : Fin 2 → ℤ, z ≠ 0 →
      4 * r ^ 2 ≤ ∑ i : Fin 2, (∑ j : Fin 2, B i j * (z j : ℝ)) ^ 2

end SharpBounds

namespace SharpBounds
private theorem root_lattice : ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
    B.det ≠ 0 ∧ B.det^2 = 3 ∧ ∀ z : Fin 2 → ℤ, z ≠ 0 →
    (2:ℝ) ≤ ∑ i, (∑ j, B i j * (z j : ℝ))^2 := by
  classical
  let D : Fin 2 → ℝ := ![2, (3 / 2)]
  let U : Fin 2 → Fin 2 → ℝ := ![![1, (-1 / 2)], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j => Real.sqrt (D i)*U i j)
  have pos (i) : 0 ≤ D i := by fin_cases i <;> norm_num [D]
  have tri : B.IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact ((by decide : ¬ _) h).elim | norm_num [B,U]
  have diag (i) : B i i = Real.sqrt (D i) := by
    fin_cases i <;> simp [B,U]
  have detB : B.det ^ 2 = 3 := by
    rw [Matrix.det_of_isUpperTriangular tri, ← Finset.prod_pow]
    simp_rw [diag, Real.sq_sqrt (pos _)]
    norm_num [D,Fin.prod_univ_succ]
  have hB : B.det ≠ 0 := by intro h; rw [h] at detB; norm_num at detB
  refine ⟨B,hB,detB,?_⟩
  intro z hn
  let x : Fin 2 → ℝ := fun i => z i
  have hx : x ≠ 0 := by
    intro h
    apply hn
    ext i
    exact_mod_cast (show (z i : ℝ) = 0 from congrFun h i)
  have hnB : B.mulVec x ≠ 0 := fun h => hx (B.mulVec_injective_of_det_ne_zero hB (h.trans B.mulVec_zero.symm))
  obtain ⟨i,hi⟩ : ∃ i, (B.mulVec x) i ≠ 0 := by
    by_contra! h
    exact hnB (funext h)
  have hp : 0 < ∑ i, ((B.mulVec x) i)^2 := lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun k _ => sq_nonneg ((B.mulVec x) k)) (Finset.mem_univ i))
  let q : ℤ := z 0 ^ 2 + z 1 ^ 2 - (z 0 * z 1)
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

theorem target_bound : target_pred (0.90689968211710892529) := by
  obtain ⟨B,hn,hB,minimum⟩ := root_lattice
  let r := Real.sqrt 2 / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2 : r^2 = 1/2 := by dsimp [r]; rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨B,r,hr,hn,?_,?_⟩
  · have hp : (3.14159265358979323846:ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d20]
    have hd : |B.det| ≤ 1.73205080756887729352744634152 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [sq_abs,hB]; norm_num
    rw [hr2]
    linarith only [hd,hp]
  · intro z hz
    rw [hr2]
    exact le_trans (by norm_num) (minimum z hz)
end SharpBounds

#print axioms SharpBounds.target_bound
