module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ek/b94-ekr-n9-k4/ (exclude .lake/) -/


namespace SharpBounds

/-- Erdős–Ko–Rado Intersecting 4-Family on [9] ≥ C (Exact 56) (Star family maximum for 4-uniform intersecting families on 9 elements). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  2 * 4 ≤ 9 ∧
  C ≤ ((Finset.filter (fun s : Finset (Fin 9) => (0 : Fin 9) ∈ s) (Finset.powersetCard 4 Finset.univ)).card : ℝ)

theorem target_bound : target_pred (56) := by
  unfold target_pred
  constructor
  · norm_num
  · have he := Finset.card_filter_powersetCard_subset
      ({(0 : Fin 9)} : Finset (Fin 9)) Finset.univ 4
      (Finset.subset_univ _) (by norm_num)
    simp only [Finset.singleton_subset_iff, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at he
    rw [he]
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
      Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
