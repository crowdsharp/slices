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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/je/b60-jensen-variance-nonneg/ (exclude .lake/) -/


namespace SharpBounds

/-- Second moment dominates squared mean on any finite uniform space (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (X : Fin n → ℝ), 0 < n →
    C * ((∑ i : Fin n, X i) / (n : ℝ)) ^ 2 ≤ (∑ i : Fin n, (X i) ^ 2) / (n : ℝ)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n X hn
  let Y (i : Fin n) := X i
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) Y (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  change 1 * ((∑ i : Fin n, Y i) / n)^2 ≤ (∑ i : Fin n, (Y i)^2) / n
  simp only [one_mul]
  apply (le_div_iff₀ hnR).mpr
  calc
    _ = (∑ i : Fin n, Y i)^2 / n := by field_simp [hnR.ne']
    _ ≤ _ := (div_le_iff₀ hnR).mpr (by simpa only [mul_comm] using hc)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
