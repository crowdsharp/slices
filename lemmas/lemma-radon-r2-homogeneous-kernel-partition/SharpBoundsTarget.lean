import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Push

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_radon_r2_homogeneous_kernel_partition/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Radon's Theorem (r = 2 Base Case of Tverberg): Every d + 2 Points in ℝ^d Split into Two Intersecting Convex Hulls (`lemma-radon-r2-homogeneous-kernel-partition`): The d + 2 lifted vectors (pts_i, 1) ∈ ℝ^{d+1} are linearly dependent (d + 2 > d + 1), giving α ≠ 0 with ∑ α_i = 0 and ∑ α_i pts_i = 0; separating α_i > 0 from α_i < 0 and dividing by S = ∑_{α_i>0} α_i > 0 constructs the common convex-hull point! -/
def lemma_radon_r2_homogeneous_kernel_partition_spec : Prop :=
  ∀ (d : ℕ) (pts : Fin (d + 2) → Fin d → ℝ),
    ∃ (side : Fin (d + 2) → Bool) (w : Fin (d + 2) → ℝ) (x_star : Fin d → ℝ),
      (∀ i, 0 ≤ w i) ∧
      (∑ i ∈ Finset.univ.filter (fun i => side i = true), w i) = 1 ∧
      (∑ i ∈ Finset.univ.filter (fun i => side i = false), w i) = 1 ∧
      (∀ j : Fin d, (∑ i ∈ Finset.univ.filter (fun i => side i = true), w i * pts i j) = x_star j) ∧
      (∀ j : Fin d, (∑ i ∈ Finset.univ.filter (fun i => side i = false), w i * pts i j) = x_star j)

private theorem radonWeights (N d : ℕ) (hN : d+2 ≤ N)
    (pts : Fin N → Fin d → ℝ) :
    ∃ (side : Fin N → Bool) (w : Fin N → ℝ) (x : Fin d → ℝ),
      (∀ i, 0 ≤ w i) ∧
      (∑ i ∈ Finset.univ.filter (fun i => side i = true), w i) = 1 ∧
      (∑ i ∈ Finset.univ.filter (fun i => side i = false), w i) = 1 ∧
      (∀ j : Fin d, (∑ i ∈ Finset.univ.filter (fun i => side i = true), w i * pts i j) = x j) ∧
      (∀ j : Fin d, (∑ i ∈ Finset.univ.filter (fun i => side i = false), w i * pts i j) = x j) := by
  classical
  have hind : ¬ AffineIndependent ℝ pts := by
    intro h
    have hc := h.card_le_finrank_succ
    have hd := Submodule.finrank_le (vectorSpan ℝ (Set.range pts))
    rw [Module.finrank_pi, Fintype.card_fin] at hd
    rw [Fintype.card_fin] at hc
    omega
  rw [affineIndependent_iff] at hind
  push_neg at hind
  obtain ⟨S, a, htotal, hvec, i, hi, hai⟩ := hind
  let b : Fin N → ℝ := fun j => if j ∈ S then a j else 0
  have hb : ∑ i, b i = 0 := by simpa [b, Finset.sum_filter] using htotal
  have hv : (∑ i, b i • pts i) = 0 := by
    simpa [b, ite_smul, Finset.sum_filter] using hvec
  have hnz : ∃ i ∈ (Finset.univ : Finset (Fin N)), b i ≠ 0 :=
    ⟨i, Finset.mem_univ _, by simpa only [b, hi, ite_true] using hai⟩
  obtain ⟨p, hp, hbp⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero b hb hnz
  let P := Finset.univ.filter (fun i => 0 ≤ b i)
  let M := Finset.univ.filter (fun i => b i < 0)
  let A := ∑ i ∈ P, b i
  have hpos : 0 < A := Finset.sum_pos'
    (fun i hi => (Finset.mem_filter.mp hi).2)
    ⟨p, Finset.mem_filter.mpr ⟨hp, hbp.le⟩, hbp⟩
  have hmass : (∑ i ∈ M, b i) + A = 0 := by
    simpa only [M, A, P, not_lt, hb] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => b i < 0) b)
  have hcoord (j : Fin d) : (∑ i ∈ M, b i * pts i j) + (∑ i ∈ P, b i * pts i j) = 0 := by
    have h : ∑ i, b i * pts i j = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hv j
    simpa only [M, P, not_lt, h] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => b i < 0) (fun i => b i * pts i j))
  let side (i : Fin N) := decide (0 ≤ b i)
  let w (i : Fin N) := (if 0 ≤ b i then b i else -b i) / A
  let x (j : Fin d) := ∑ i ∈ P, w i * pts i j
  have Ps : Finset.univ.filter (fun i => side i = true) = P := by simp only [side, P, decide_eq_true_eq]
  have Ms : Finset.univ.filter (fun i => side i = false) = M := by simp only [side, M, decide_eq_false_iff_not, not_le]
  have wP (i : Fin N) (hi : i ∈ P) : w i = b i / A := by simp only [w, (Finset.mem_filter.mp hi).2, ite_true]
  have wM (i : Fin N) (hi : i ∈ M) : w i = -(b i / A) := by
    simp only [w, not_le.mpr (Finset.mem_filter.mp hi).2, ite_false, neg_div]
  refine ⟨side, w, x, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · apply div_nonneg _ hpos.le
    split
    · assumption
    · exact neg_nonneg.mpr (lt_of_not_ge ‹¬ 0 ≤ b i›).le
  · rw [Ps, Finset.sum_congr rfl wP, ← Finset.sum_div, show (∑ i ∈ P, b i) = A from rfl,
      div_self hpos.ne']
  · rw [Ms, Finset.sum_congr rfl wM, Finset.sum_neg_distrib, ← Finset.sum_div,
      show (∑ i ∈ M, b i) = -A by linarith, neg_div, div_self hpos.ne', neg_neg]
  · intro j
    rw [Ps]
  · intro j
    rw [Ms]
    change (∑ i ∈ M, w i * pts i j) = ∑ i ∈ P, w i * pts i j
    calc
      _ = -(∑ i ∈ M, b i * pts i j) / A := by
        rw [neg_div, Finset.sum_congr rfl (fun i hi => by rw [wM i hi, neg_mul, div_mul_eq_mul_div]),
          Finset.sum_neg_distrib, ← Finset.sum_div]
      _ = (∑ i ∈ P, b i * pts i j) / A := by congr 1; linarith [hcoord j]
      _ = _ := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i hi => by rw [wP i hi, div_mul_eq_mul_div]

theorem target_lemma : lemma_radon_r2_homogeneous_kernel_partition_spec := by
  intro d pts
  exact radonWeights (d+2) d le_rfl pts

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
