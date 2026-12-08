module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.Ackermann
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ac/b78-ackermann-3-3/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Ackermann–Péter recursive function A(m, n). -/
def ackermann : ℕ → ℕ → ℕ
  | 0, n => n + 1
  | m + 1, 0 => ackermann m 1
  | m + 1, n + 1 => ackermann m (ackermann (m + 1) n)

/-- Ackermann–Péter value `A(3, 3) = 2^(3 + 3) - 3 = 61 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((ackermann 3 3 : ℕ) : ℝ)

theorem target_bound : target_pred (61) := by
  unfold target_pred
  have heq : ∀ m n, ackermann m n = ack m n := by
    intro m
    induction m with
    | zero =>
      intro n
      simp only [ackermann, ack_zero]
    | succ m ih =>
      intro n
      induction n with
      | zero => simpa only [ackermann, ack_succ_zero] using ih 1
      | succ n ih' => simp only [ackermann, ack_succ_succ, ih', ih]
  norm_num [heq, ack_three]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
