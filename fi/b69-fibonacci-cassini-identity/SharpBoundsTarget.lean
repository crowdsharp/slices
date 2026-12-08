module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fi/b69-fibonacci-cassini-identity/ (exclude .lake/) -/


namespace SharpBounds

/-- Cassini's Fibonacci identity magnitude bound `|(F_{n-1}*F_{n+1} : ℝ) - (F_n : ℝ)^2| ≤ C` for `n ≥ 1` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    |((Nat.fib (n - 1) : ℝ) * (Nat.fib (n + 1) : ℝ)) - ((Nat.fib n : ℝ) ^ 2)| ≤ C

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  have h : ∀ m : ℕ, |(m.fib : ℝ) * ((m + 2).fib : ℝ) - ((m + 1).fib : ℝ) ^ 2| = 1 := by
    intro m
    induction m with
    | zero => norm_num [Nat.fib_add_two]
    | succ k ih =>
      change |((k + 1).fib : ℝ) * ((k + 3).fib : ℝ) - ((k + 2).fib : ℝ) ^ 2| = 1
      have hk : (k + 3).fib = (k + 1).fib + (k + 2).fib := Nat.fib_add_two
      rw [hk, Nat.cast_add, show ((k + 1).fib : ℝ) * (((k + 1).fib : ℝ) + ((k + 2).fib : ℝ)) - ((k + 2).fib : ℝ) ^ 2 =
        -((k.fib : ℝ) * ((k + 2).fib : ℝ) - ((k + 1).fib : ℝ) ^ 2) by
          rw [Nat.fib_add_two (n := k), Nat.cast_add]
          ring, abs_neg]
      exact ih
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
    simpa only [Nat.succ_sub_one] using (h k).le

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
