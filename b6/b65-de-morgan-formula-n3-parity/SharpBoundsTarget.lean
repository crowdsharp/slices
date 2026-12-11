module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/de/b65-de-morgan-formula-n3-parity/ (exclude .lake/) -/


namespace SharpBounds

/-- Full sensitivity of 3-bit XOR parity: at every `(a, b, c) : Bool × Bool × Bool`, all `3` single-bit flips change parity (`C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c : Bool,
    let f := fun x y z : Bool => xor (xor x y) z
    let s := (if f (!a) b c ≠ f a b c then (1 : ℝ) else 0) +
             (if f a (!b) c ≠ f a b c then 1 else 0) +
             (if f a b (!c) ≠ f a b c then 1 else 0)
    C ≤ s

theorem target_bound : target_pred (3) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
