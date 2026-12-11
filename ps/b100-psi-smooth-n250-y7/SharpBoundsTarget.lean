module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ps/b100-psi-smooth-n250-y7/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact 7-Smooth Integer Count Ψ(250, 7) ≥ C (Exact 75) (Exact 7-friable integer count up to N = 250). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun m => ∀ p ∈ m.primeFactors, p ≤ 7) (Finset.Icc 1 250)).card : ℝ)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (75) := by
  unfold target_pred
  let s : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28, 30, 32, 35, 36, 40, 42, 45, 48, 49, 50, 54, 56, 60, 63, 64, 70, 72, 75, 80, 81, 84, 90, 96, 98, 100, 105, 108, 112, 120, 125, 126, 128, 135, 140, 144, 147, 150, 160, 162, 168, 175, 180, 189, 192, 196, 200, 210, 216, 224, 225, 240, 243, 245, 250}
  have hs : s ⊆ Finset.filter (fun m => ∀ p ∈ m.primeFactors, p ≤ 7) (Finset.Icc 1 250) := by
    intro m hm
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Finset.mem_filter, Finset.mem_Icc, ← Nat.toFinset_factors,
          List.mem_toFinset, Nat.primeFactorsList_ofNat] <;>
        norm_num [List.mem_cons, List.not_mem_nil, or_imp, forall_and, forall_eq])
  have hc : s.card = 75 := by decide
  have hb := Finset.card_le_card hs
  rw [hc] at hb
  have hr : (75 : ℝ) ≤ ((Finset.filter (fun m => ∀ p ∈ m.primeFactors, p ≤ 7) (Finset.Icc 1 250)).card : ℝ) := by exact_mod_cast hb
  exact le_trans (by norm_num) hr

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
