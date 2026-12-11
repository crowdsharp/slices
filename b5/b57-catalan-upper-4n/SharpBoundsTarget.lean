module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b57-catalan-upper-4n/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Universal Catalan Upper Bound:
    `C_n ≤ C · 4^n / (n + 1)` for all `n` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, ((Nat.choose (2 * n) n / (n + 1) : ℕ) : ℝ) ≤ C * (4 : ℝ) ^ n / ((n : ℝ) + 1)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n
  rw [one_mul]
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  have hchoose : Nat.choose (2 * n) n ≤ 4 ^ n := by
    simpa only [pow_mul, show (2 : ℕ) ^ 2 = 4 by rfl] using Nat.choose_le_two_pow (2 * n) n
  calc
    ((Nat.choose (2 * n) n / (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1)
        ≤ (Nat.choose (2 * n) n : ℝ) := by exact_mod_cast Nat.div_mul_le_self (Nat.choose (2 * n) n) (n + 1)
    _ ≤ (4 : ℝ) ^ n := by exact_mod_cast hchoose

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
