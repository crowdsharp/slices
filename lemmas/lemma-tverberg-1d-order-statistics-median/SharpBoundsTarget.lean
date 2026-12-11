import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_tverberg_1d_order_statistics_median/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- 1D Tverberg Exact Solution (d = 1): Every 2r − 1 Real Numbers Split into r Intervals Meeting at the Median x_{(r)} (`lemma-tverberg-1d-order-statistics-median`): Sorting 2r − 1 points in ℝ¹ as x₁ ≤ ⋯ ≤ x_{2r−1}, the singleton {x_r} together with the r − 1 nested pairs {x_k, x_{2r−k}} (1 ≤ k < r) form r disjoint sets whose convex hulls all contain the median x_r! -/
def lemma_tverberg_1d_order_statistics_median_spec : Prop :=
  ∀ (r : ℕ) (pts : Fin (2 * r + 1) → ℝ),
    ∃ (part : Fin (2 * r + 1) → Fin (r + 1)) (w : Fin (2 * r + 1) → ℝ) (med : ℝ),
      (∀ i, 0 ≤ w i) ∧
      (∀ q : Fin (r + 1), (∑ i ∈ Finset.univ.filter (fun i => part i = q), w i) = 1) ∧
      (∀ q : Fin (r + 1), (∑ i ∈ Finset.univ.filter (fun i => part i = q), w i * pts i) = med)

theorem target_lemma : lemma_tverberg_1d_order_statistics_median_spec := by
  intro r pts
  classical
  let e := Tuple.sort pts
  let sorted := pts ∘ e
  have hs : Monotone sorted := Tuple.monotone_sort pts
  let center : Fin (2*r+1) := ⟨r, by omega⟩
  let med := sorted center
  let lo (q : Fin (r+1)) : Fin (2*r+1) := ⟨q.val, by have := q.isLt; omega⟩
  let hi (q : Fin (r+1)) : Fin (2*r+1) := ⟨2*r-q.val, by omega⟩
  let part (i : Fin (2*r+1)) : Fin (r+1) := ⟨min i.val (2*r-i.val), by omega⟩
  let lower (q : Fin (r+1)) :=
    if sorted (hi q) = sorted (lo q) then 1
    else (sorted (hi q) - med) / (sorted (hi q) - sorted (lo q))
  have hlo (q : Fin (r+1)) : sorted (lo q) ≤ med := hs (Fin.le_iff_val_le_val.mpr (by dsimp [lo, center]; omega))
  have hhi (q : Fin (r+1)) : med ≤ sorted (hi q) := hs (Fin.le_iff_val_le_val.mpr (by dsimp [hi, center]; omega))
  have hweight (q : Fin (r+1)) : 0 ≤ lower q ∧ lower q ≤ 1 := by
    by_cases h : sorted (hi q) = sorted (lo q)
    · simp only [lower, h, ite_true, zero_le_one, le_rfl, and_self]
    · simp only [lower, h, ite_false]
      have hd : 0 < sorted (hi q) - sorted (lo q) := sub_pos.mpr (lt_of_le_of_ne ((hlo q).trans (hhi q)) (Ne.symm h))
      exact ⟨div_nonneg (sub_nonneg.mpr (hhi q)) hd.le, (div_le_iff₀ hd).mpr (by linarith [hlo q])⟩
  have hcomb (q : Fin (r+1)) : lower q * sorted (lo q) + (1 - lower q) * sorted (hi q) = med := by
    by_cases h : sorted (hi q) = sorted (lo q)
    · simp only [lower, h, ite_true, one_mul, sub_self, zero_mul, add_zero]
      linarith [hlo q, hhi q]
    · simp only [lower, h, ite_false]
      have hd : sorted (hi q) - sorted (lo q) ≠ 0 := sub_ne_zero.mpr h
      field_simp
      ring
  let w (i : Fin (2*r+1)) := if i.val ≤ r then lower (part i) else 1 - lower (part i)
  have hw (i : Fin (2*r+1)) : 0 ≤ w i := by
    dsimp only [w]
    split
    · exact (hweight (part i)).1
    · exact sub_nonneg.mpr (hweight (part i)).2
  have hloPart (q : Fin (r+1)) : part (lo q) = q := by
    apply Fin.ext
    dsimp only [part, lo]
    omega
  have hhiPart (q : Fin (r+1)) : part (hi q) = q := by
    apply Fin.ext
    dsimp only [part, hi]
    omega
  have hmem (q : Fin (r+1)) : (Finset.univ.filter (fun i => part i = q)) = {lo q,hi q} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hh := congrArg Fin.val h
      change min i.val (2*r-i.val) = q.val at hh
      have := i.isLt
      by_cases hir : i.val ≤ r
      · exact Or.inl (Fin.ext (by dsimp only [lo]; omega))
      · exact Or.inr (Fin.ext (by dsimp only [hi]; omega))
    · rintro (rfl | rfl)
      · exact hloPart q
      · exact hhiPart q
  have hwlo (q : Fin (r+1)) : w (lo q) = lower q := by
    simp only [w, hloPart, show (lo q).val ≤ r by have := q.isLt; exact Nat.le_of_lt_succ this, ite_true]
  have hw1 (q : Fin (r+1)) :
      (∑ i ∈ Finset.univ.filter (fun i => part i = q), w i) = 1 := by
    rw [hmem]
    by_cases hq : q.val = r
    · have he : lo q = hi q := Fin.ext (by dsimp [lo, hi]; omega)
      rw [← he, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton, hwlo]
      simp only [lower, ← he, ite_true]
    · have hn : lo q ≠ hi q := fun he => by
        have hh := congrArg Fin.val he
        dsimp [lo, hi] at hh
        omega
      have hh : ¬ (hi q).val ≤ r := by dsimp only [hi]; have := q.isLt; omega
      rw [Finset.sum_pair hn, hwlo]
      simp only [w, hh, ite_false, hhiPart]
      ring
  have hwp (q : Fin (r+1)) :
      (∑ i ∈ Finset.univ.filter (fun i => part i = q), w i * sorted i) = med := by
    rw [hmem]
    by_cases hq : q.val = r
    · have he : lo q = hi q := Fin.ext (by dsimp [lo, hi]; omega)
      have he' : lo q = center := Fin.ext (by exact hq)
      rw [← he, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton, hwlo]
      simp only [lower, ← he, ite_true, one_mul, he', med]
    · have hn : lo q ≠ hi q := fun he => by
        have hh := congrArg Fin.val he
        dsimp [lo, hi] at hh
        omega
      have hh : ¬ (hi q).val ≤ r := by dsimp only [hi]; have := q.isLt; omega
      rw [Finset.sum_pair hn, hwlo]
      simp only [w, hh, ite_false, hhiPart, hcomb]
  refine ⟨part ∘ e.symm, w ∘ e.symm, med, fun i => hw _, ?_, ?_⟩
  · intro q
    rw [Finset.sum_filter]
    rw [← Equiv.sum_comp e (fun i => if (part ∘ e.symm) i = q then (w ∘ e.symm) i else 0)]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, ← Finset.sum_filter] using hw1 q
  · intro q
    rw [Finset.sum_filter]
    rw [← Equiv.sum_comp e (fun i => if (part ∘ e.symm) i = q then (w ∘ e.symm) i * pts i else 0)]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, sorted, ← Finset.sum_filter] using hwp q

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
