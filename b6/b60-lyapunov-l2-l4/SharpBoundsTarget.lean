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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ly/b60-lyapunov-l2-l4/ (exclude .lake/) -/


namespace SharpBounds

/-- Lyapunov's moment inequality `(E[X^2])^2 ≤ C * E[X^4]` on finite uniform spaces (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (X : Fin n → ℝ), 0 < n →
    ((∑ i : Fin n, (X i) ^ 2) / (n : ℝ)) ^ 2 ≤ C * ((∑ i : Fin n, (X i) ^ 4) / (n : ℝ))

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro n X hn
  let Y (i : Fin n) := (X i)^2
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) Y (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  change ((∑ i : Fin n, Y i) / n)^2 ≤ 1 * ((∑ i : Fin n, (X i)^4) / n)
  simp only [one_mul]
  have h4 : (∑ i : Fin n, (X i)^4) = ∑ i : Fin n, (Y i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [Y]
    rw [← pow_mul]
  rw [h4]
  apply (le_div_iff₀ hnR).mpr
  calc
    _ = (∑ i : Fin n, Y i)^2 / n := by field_simp [hnR.ne']
    _ ≤ _ := (div_le_iff₀ hnR).mpr (by simpa only [mul_comm] using hc)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
