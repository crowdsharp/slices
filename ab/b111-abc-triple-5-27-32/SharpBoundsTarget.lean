module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ab/b111-abc-triple-5-27-32/ (exclude .lake/) -/


namespace SharpBounds

/-- abc Triple (5, 27, 32): rad(abc) ≤ C (Exact 30 < 32) (Coprime abc hit 5 + 27 = 32 with compression ratio 32/30 ≈ 1.067). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  Nat.Coprime 5 27 ∧ 5 + 27 = 32 ∧
  ((∏ p ∈ (5 * 27 * 32).primeFactors, p : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (32) := by
  unfold target_pred
  have hp2 : Nat.Prime 2 := by norm_num
  have hp3 : Nat.Prime 3 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have he : (5 * 27 * 32 : ℕ) = (((2 ^ 5 : ℕ) * (3 ^ 3 : ℕ)) * (5 ^ 1 : ℕ)) := by norm_num
  have hrad : (5 * 27 * 32 : ℕ).primeFactors = {2, 3, 5} := by
    rw [he]
    simp only [Nat.primeFactors_mul (show (2 ^ 5 : ℕ) ≠ 0 by norm_num) (show (3 ^ 3 : ℕ) ≠ 0 by norm_num), Nat.primeFactors_mul (show ((2 ^ 5 : ℕ) * (3 ^ 3 : ℕ)) ≠ 0 by norm_num) (show (5 ^ 1 : ℕ) ≠ 0 by norm_num), Nat.primeFactors_pow 2 (show (5 : ℕ) ≠ 0 by norm_num), hp2.primeFactors, Nat.primeFactors_pow 3 (show (3 : ℕ) ≠ 0 by norm_num), hp3.primeFactors, Nat.primeFactors_pow 5 (show (1 : ℕ) ≠ 0 by norm_num), hp5.primeFactors] <;>
      (ext p; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto)
  refine ⟨by decide, by norm_num, ?_⟩
  rw [hrad]
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
