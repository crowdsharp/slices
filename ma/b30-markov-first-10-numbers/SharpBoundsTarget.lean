module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b30-markov-first-10-numbers/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Certified count `≥ C` of distinct Markov numbers `c ≤ 200` (`C = 9` exact). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 1 200).filter (fun c =>
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c)).card : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (9) := by
  unfold target_pred
  let S : Finset ℕ := {1, 2, 5, 13, 29, 34, 89, 169, 194}
  have hS : S ⊆ ((Finset.Icc 1 200).filter (fun c =>
      ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a^2+b^2+c^2=3*a*b*c)) := by
    intro c hc
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨by decide,1,1,by decide,by decide,by decide,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨by decide,1,1,by decide,by decide,by decide,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨by decide,1,2,by decide,by decide,by decide,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨by decide,1,5,by decide,by decide,by decide,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨by decide,2,5,by decide,by decide,by decide,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨by decide,1,13,by decide,by decide,by decide,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨by decide,1,34,by decide,by decide,by decide,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨by decide,2,29,by decide,by decide,by decide,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨by decide,5,13,by decide,by decide,by decide,by norm_num⟩
  have hc := Finset.card_le_card hS
  rw [show S.card = 9 by decide] at hc
  exact_mod_cast hc

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
