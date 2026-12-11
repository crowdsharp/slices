module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b60-chebyshev-ineq-finite/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Sharp Chebyshev inequality on a finite uniform space (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (X : Fin n → ℝ) (t : ℝ), 0 < n → 0 < t →
    let μ : ℝ := (∑ i : Fin n, X i) / (n : ℝ)
    let v : ℝ := (∑ i : Fin n, (X i - μ) ^ 2) / (n : ℝ)
    ((Finset.univ.filter (fun i : Fin n => t ≤ |X i - μ|)).card : ℝ) / (n : ℝ) ≤ C * v / t ^ 2

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro n X t hn ht
  let mu : ℝ := (∑ i : Fin n, X i) / (n : ℝ)
  let Y (i : Fin n) := (X i - mu)^2
  let s := Finset.univ.filter (fun i : Fin n => t ≤ |X i - mu|)
  have h0 (i : Fin n) : 0 ≤ Y i := sq_nonneg _
  have ht0 : 0 < t^2 := pow_pos ht 2
  have hmem (i : Fin n) (hi : i ∈ s) : t^2 ≤ Y i := by
    change t^2 ≤ (X i - mu)^2
    rw [← sq_abs (X i - mu)]
    exact pow_le_pow_left₀ ht.le (Finset.mem_filter.mp hi).2 2
  have hcard : (s.card : ℝ) * (t^2) ≤ ∑ i : Fin n, Y i := calc
    _ = ∑ i ∈ s, (t^2) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, Y i := Finset.sum_le_sum hmem
    _ ≤ ∑ i : Fin n, Y i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => h0 i)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  change (s.card : ℝ) / n ≤ 1 * ((∑ i : Fin n, Y i) / n) / (t^2)
  calc
    _ ≤ ((∑ i : Fin n, Y i) / (t^2)) / n :=
      div_le_div_of_nonneg_right ((le_div_iff₀ ht0).mpr hcard) hnR.le
    _ = _ := by ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
