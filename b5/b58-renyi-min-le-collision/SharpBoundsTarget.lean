module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/re/b58-renyi-min-le-collision/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Rényi Min-Entropy vs. Collision Entropy:
    for all `i`, `-log(p_i) ≥ ...` / `∑ p_j² ≤ max_j p_j`, i.e., `∑ p_j² ≤ C · M` when `∀ j, p_j ≤ M` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ) (M : ℝ),
    (∀ i, 0 ≤ p i) → (∑ i : Fin n, p i) = 1 → (∀ i, p i ≤ M) →
    (∑ i : Fin n, (p i) ^ 2) ≤ C * M

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n p M hp hp1 hm
  rw [one_mul]
  calc
    (∑ i : Fin n, (p i)^2) ≤ ∑ i : Fin n, p i * M :=
      Finset.sum_le_sum fun i _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hm i) (hp i)
    _ = M := by rw [← Finset.sum_mul, hp1, one_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
