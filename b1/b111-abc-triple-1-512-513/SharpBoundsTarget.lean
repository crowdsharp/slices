module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Tauto

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ab/b111-abc-triple-1-512-513/ (exclude .lake/) -/


namespace SharpBounds

/-- abc Triple (1, 512, 513): rad(abc) ≤ C (Exact 114 < 513) (Coprime abc hit 1 + 512 = 513 with compression ratio 513/114 ≈ 4.500). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  Nat.Coprime 1 512 ∧ 1 + 512 = 513 ∧
  ((∏ p ∈ (1 * 512 * 513).primeFactors, p : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (114) := by
  unfold target_pred
  have hp2 : Nat.Prime 2 := by norm_num
  have hp3 : Nat.Prime 3 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have he : (1 * 512 * 513 : ℕ) = (((2 ^ 9 : ℕ) * (3 ^ 3 : ℕ)) * (19 ^ 1 : ℕ)) := by norm_num
  have hrad : (1 * 512 * 513 : ℕ).primeFactors = {2, 3, 19} := by
    rw [he]
    simp only [Nat.primeFactors_mul (show (2 ^ 9 : ℕ) ≠ 0 by norm_num) (show (3 ^ 3 : ℕ) ≠ 0 by norm_num), Nat.primeFactors_mul (show ((2 ^ 9 : ℕ) * (3 ^ 3 : ℕ)) ≠ 0 by norm_num) (show (19 ^ 1 : ℕ) ≠ 0 by norm_num), Nat.primeFactors_pow 2 (show (9 : ℕ) ≠ 0 by norm_num), hp2.primeFactors, Nat.primeFactors_pow 3 (show (3 : ℕ) ≠ 0 by norm_num), hp3.primeFactors, Nat.primeFactors_pow 19 (show (1 : ℕ) ≠ 0 by norm_num), hp19.primeFactors]
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨by decide, by norm_num, ?_⟩
  rw [hrad]
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
