/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-hardy-littlewood-polya-majorization`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-hardy-littlewood-polya-majorization/ (exclude .lake/) -/

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith

/- @donor: sorted-prefix-dot-domination | Abel summation turns prefix domination and equal totals into signed decreasing weighted-sum domination. -/
section CrowdSharpDonor

private def padded {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n then x ⟨i, hi⟩ else 0

private theorem prefix_range {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), x i) =
      ∑ j ∈ Finset.range (k.val+1), padded x j := by
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
  · intro i _ j _ h
    exact Fin.ext h
  · intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact ⟨⟨j,hj'.trans_lt k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
  · intro i _
    simp [padded, i.isLt]

theorem crowdsharp_prefix_implies_sorted_dot {n : ℕ} (x y w : Fin n → ℝ)
    (hw : Antitone w) (htotal : ∑ i, x i = ∑ i, y i)
    (hp : ∀ k : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), x i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), y i) :
    (∑ i, w i * x i) ≤ ∑ i, w i * y i := by
  let d := fun i : ℕ => padded y i - padded x i
  have hzero : (∑ i ∈ Finset.range n, d i) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range d]
    simp [d, padded, Finset.sum_sub_distrib, htotal]
  have hby := Finset.sum_range_by_parts (padded w) d n
  simp only [smul_eq_mul, hzero, mul_zero, zero_sub] at hby
  have hnonpos : (∑ i ∈ Finset.range (n-1),
      (padded w (i+1)-padded w i) * (∑ j ∈ Finset.range (i+1), d j)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hi0 : i < n := by omega
    have hi1 : i+1 < n := by omega
    have hdiff : padded w (i+1) - padded w i ≤ 0 := by
      simp only [padded, dite_eq_left hi0, dite_eq_left hi1, sub_nonpos]
      exact hw (show (⟨i,hi0⟩ : Fin n) ≤ ⟨i+1,hi1⟩ from Nat.le_succ i)
    have hprefix := hp ⟨i, hi0⟩
    rw [prefix_range, prefix_range] at hprefix
    have hpre : 0 ≤ ∑ j ∈ Finset.range (i+1), d j := by
      simpa only [d, Finset.sum_sub_distrib, sub_nonneg] using hprefix
    exact mul_nonpos_of_nonpos_of_nonneg hdiff hpre
  have hpos : 0 ≤ ∑ i ∈ Finset.range n, padded w i * d i :=
    hby.symm ▸ neg_nonneg.mpr hnonpos
  rw [← Fin.sum_univ_eq_sum_range (fun i => padded w i * d i)] at hpos
  simpa [d, padded, mul_sub, Finset.sum_sub_distrib, sub_nonneg] using hpos

example {n : ℕ} (x w : Fin n → ℝ) (hw : Antitone w) :
    (∑ i, w i * x i) ≤ ∑ i, w i * x i :=
  crowdsharp_prefix_implies_sorted_dot x x w hw rfl (fun _ => le_rfl)

end CrowdSharpDonor
/- @end_donor -/

namespace SharpBounds

/-- Grand Problem Specification — Hardy–Littlewood–Pólya Majorization Theorem (`summit-hardy-littlewood-polya-majorization`):
    For nonincreasing vectors `x, y : Fin n → ℝ`, `x` is majorized by `y` (equal total sum and dominated prefix sums)
    if and only if `x = M y` for some doubly stochastic matrix `M`.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-hardy-littlewood-polya-majorization/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ),
    (∀ i j : Fin n, i ≤ j → x j ≤ x i ∧ y j ≤ y i) →
    (((∑ i : Fin n, x i = ∑ i : Fin n, y i) ∧
      (∀ k : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), x i) ≤
                    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), y i))) ↔
     (∃ M : Fin n → Fin n → ℝ,
       (∀ i j : Fin n, 0 ≤ M i j) ∧
       (∀ i : Fin n, ∑ j : Fin n, M i j = 1) ∧
       (∀ j : Fin n, ∑ i : Fin n, M i j = 1) ∧
       (∀ i : Fin n, x i = ∑ j : Fin n, M i j * y j)))

private theorem prefix_of_doubly_stochastic {n : ℕ} (x y : Fin n → ℝ) (hy : Antitone y)
    (M : Fin n → Fin n → ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j = 1) (hc : ∀ j, ∑ i, M i j = 1)
    (he : ∀ i, x i = ∑ j, M i j * y j) :
    (∑ i, x i) = ∑ i, y i ∧
      ∀ k : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), x i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), y i := by
  constructor
  · simp_rw [he]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hc]
  · intro k
    let s := Finset.univ.filter (fun i : Fin n => i ≤ k)
    let w (j : Fin n) := ∑ i ∈ s, M i j
    change (∑ i ∈ s, x i) ≤ ∑ i ∈ s, y i
    have hw0 (j : Fin n) : 0 ≤ w j := Finset.sum_nonneg (fun i _ => hM i j)
    have hw1 (j : Fin n) : w j ≤ 1 := by
      rw [← hc j]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => hM i j)
    have hmass : ∑ j, w j = s.card := by
      dsimp [w]
      rw [Finset.sum_comm]
      simp [hr]
    have hx : (∑ i ∈ s, x i) = ∑ j, w j*y j := by
      simp_rw [he]
      rw [Finset.sum_comm]
      simp [w, Finset.sum_mul]
    have hpoint (j : Fin n) : w j*(y j-y k) ≤ if j ≤ k then y j-y k else 0 := by
      by_cases hj : j ≤ k
      · rw [ite_eq_left hj]
        simpa using mul_le_mul_of_nonneg_right (hw1 j) (sub_nonneg.mpr (hy hj))
      · rw [ite_eq_right hj]
        exact mul_nonpos_of_nonneg_of_nonpos (hw0 j) (sub_nonpos.mpr (hy (le_of_not_ge hj)))
    have hcut := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpoint j)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hx] at hcut
    linarith only [hcut]

private theorem mem_perm_hull_of_prefix {n : ℕ} (x y : Fin n → ℝ)
    (hx : Antitone x) (htotal : ∑ i, x i = ∑ i, y i)
    (hp : ∀ k : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), x i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), y i) :
    x ∈ convexHull ℝ (Set.range (fun σ : Equiv.Perm (Fin n) => y ∘ σ)) := by
  classical
  let s := Set.range (fun σ : Equiv.Perm (Fin n) => y ∘ σ)
  have hs : IsClosed (convexHull ℝ s) := ((Set.finite_range _).isCompact_convexHull ℝ).isClosed
  by_contra h
  obtain ⟨f, c, hlow, hhigh⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ s) hs h
  let a (i : Fin n) := f (Pi.single i (1:ℝ))
  have ha (z : Fin n → ℝ) : f z = ∑ i, a i * z i := by
    have hsingle (i : Fin n) : Pi.single i (z i) = z i • Pi.single i (1 : ℝ) := by
      funext j
      by_cases hj : j=i <;> simp [hj]
    calc
      _ = f (∑ i, Pi.single i (z i)) := congrArg f (Finset.univ_sum_single z).symm
      _ = _ := by simp only [map_sum, hsingle, map_smul, smul_eq_mul, a, mul_comm (z _)]
  let σ := Tuple.sortDesc a
  let w := a ∘ σ
  have hw : Antitone w := Tuple.antitone_sortDesc a
  have hmono : Monovary w x := by
    intro i j hij
    exact hw (le_of_not_ge (fun hji => (not_lt_of_ge (hx hji)) hij))
  have hcomp : (∑ i, a i * x i) ≤ ∑ i, w i * x i := by
    have hσ := hmono.sum_mul_comp_perm_le_sum_mul (σ := σ)
    have hre := Equiv.sum_comp σ (fun i => a i * x i)
    exact hre ▸ hσ
  have hnext := crowdsharp_prefix_implies_sorted_dot x y w hw htotal hp
  have hlast : (∑ i, w i * y i) = f (y ∘ σ.symm) := by
    rw [ha]
    simpa [w, Function.comp_def] using
      (Equiv.sum_comp σ (fun i => a i * y (σ.symm i)))
  have hz : y ∘ σ.symm ∈ convexHull ℝ s := subset_convexHull ℝ s ⟨σ.symm, rfl⟩
  rw [← ha] at hcomp
  exact (not_lt_of_ge (hcomp.trans (hnext.trans_eq hlast))) ((hlow _ hz).trans hhigh)

theorem target_theorem : target_conjecture := by
  classical
  intro n x y hm
  have hx : Antitone x := fun _ _ hij => (hm _ _ hij).1
  have hy : Antitone y := fun _ _ hij => (hm _ _ hij).2
  constructor
  · rintro ⟨htotal, hprefix⟩
    obtain ⟨ι, inst, w, z, hw, hsum, hz, hcombo⟩ :=
      mem_convexHull_iff_exists_fintype.mp (mem_perm_hull_of_prefix x y hx htotal hprefix)
    choose σ hσ using hz
    let M (i j : Fin n) := ∑ k : ι, if σ k i = j then w k else 0
    refine ⟨M, ?_, ?_, ?_, ?_⟩
    · intro i j
      exact Finset.sum_nonneg (fun k _ => by split <;> simp [hw])
    · intro i
      dsimp [M]
      rw [Finset.sum_comm]
      simpa [eq_comm] using hsum
    · intro j
      dsimp [M]
      rw [Finset.sum_comm]
      have hcol (k : ι) : (∑ i : Fin n, if σ k i = j then w k else 0) = w k := by
        rw [Equiv.sum_comp (σ k) (fun i => if i = j then w k else 0)]
        simp
      simpa [hcol] using hsum
    · intro i
      have hval := congrFun hcombo i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hσ, Function.comp_apply] at hval
      rw [← hval]
      simp only [M, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [ite_mul, eq_comm]
  · rintro ⟨M, hM, hr, hc, he⟩
    exact prefix_of_doubly_stochastic x y hy M hM hr hc he

end SharpBounds

#print axioms SharpBounds.target_theorem
