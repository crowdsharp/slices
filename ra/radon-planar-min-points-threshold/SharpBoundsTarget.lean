import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Push

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.RadonPlanarMinPointsThresholdBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : RadonPlanarMinPointsThresholdBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/radon-planar-min-points-threshold/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Planar Radon Theorem Minimum Point Threshold (Every N ≥ C = 4 Planar Points Split into Two Intersecting Convex Hulls) (`radon-planar-min-points-threshold`):
    Exact minimum point count C = 4 guaranteeing a 2-part intersecting convex-hull partition in R^2. -/
def RadonPlanarMinPointsThresholdBound (C : ℝ) : Prop :=
  4 ≤ C ∧
  ∀ (N : ℕ) (pts : Fin N → Fin 2 → ℝ),
    C ≤ (N : ℝ) →
    ∃ (side : Fin N → Bool) (w : Fin N → ℝ) (x_star : Fin 2 → ℝ),
      (∀ i, 0 ≤ w i) ∧
      (∑ i ∈ Finset.univ.filter (fun i => side i = true), w i) = 1 ∧
      (∑ i ∈ Finset.univ.filter (fun i => side i = false), w i) = 1 ∧
      (∀ j : Fin 2, (∑ i ∈ Finset.univ.filter (fun i => side i = true), w i * pts i j) = x_star j) ∧
      (∀ j : Fin 2, (∑ i ∈ Finset.univ.filter (fun i => side i = false), w i * pts i j) = x_star j)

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

theorem target_bound : RadonPlanarMinPointsThresholdBound (4) := by
  refine ⟨le_rfl, ?_⟩
  intro N pts hN
  exact radonWeights N 2 (by exact_mod_cast hN) pts

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
