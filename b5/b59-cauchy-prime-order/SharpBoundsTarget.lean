module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b59-cauchy-prime-order/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Cauchy's Theorem at `p = 3` on `Equiv.Perm (Fin 4)`:
    existence of an element of exact order `3 ≥ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ g : Equiv.Perm (Fin 4), orderOf g = 3 ∧ C ≤ (orderOf g : ℝ)

theorem target_bound : target_pred (3) := by
  unfold target_pred
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hd : 3 ∣ Fintype.card (Equiv.Perm (Fin 4)) := by
    norm_num [Fintype.card_perm, Fintype.card_fin, Nat.factorial]
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := Equiv.Perm (Fin 4)) 3 hd
  exact ⟨g, hg, by norm_num [hg]⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
