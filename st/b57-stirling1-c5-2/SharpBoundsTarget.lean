module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b57-stirling1-c5-2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Unsigned Stirling Number `c(5, 2) = 50`:
    coefficient of `x^2` in `x(x+1)(x+2)(x+3)(x+4)` (`∑_{i<j<k} ...` = `50 ≥ C`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
    let fixed := (Finset.univ.filter (fun i : Fin 5 => σ i = i)).card
    let two_cyc := (Finset.univ.filter (fun i : Fin 5 => σ i ≠ i ∧ σ (σ i) = i)).card / 2
    let three_cyc := (Finset.univ.filter (fun i : Fin 5 => σ i ≠ i ∧ σ (σ i) ≠ i ∧ σ (σ (σ i)) = i)).card / 3
    let four_cyc := (Finset.univ.filter (fun i : Fin 5 => σ i ≠ i ∧ σ (σ i) ≠ i ∧ σ (σ (σ i)) ≠ i ∧ σ (σ (σ (σ i))) = i)).card / 4
    let five_cyc := (Finset.univ.filter (fun i : Fin 5 => σ i ≠ i ∧ σ (σ i) ≠ i ∧ σ (σ (σ i)) ≠ i ∧ σ (σ (σ (σ i))) ≠ i)).card / 5
    fixed + two_cyc + three_cyc + four_cyc + five_cyc = 2)).card : ℝ)

theorem target_bound : target_pred (50) := by
  unfold target_pred
  first
  | solve | rfl
  | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_perm, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  | solve | simp
  | solve | constructor <;> (norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_perm, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul] <;> ring)
  | solve | ring
  | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_perm, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul] <;> linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
