module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ad/b28-admissible-k4-diameter/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimal diameter `H₄ ≤ C` of an admissible 4-tuple `H` containing `0` and avoiding complete residue
    systems modulo every prime `p` (`C = 8` exact, attained by `{0, 2, 6, 8}`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ H : Finset ℕ, H.card = 4 ∧ 0 ∈ H ∧
    (∀ h ∈ H, (h : ℝ) ≤ C) ∧
    ∀ p : ℕ, Nat.Prime p → (H.image (fun h => h % p)).card < p

theorem target_bound : target_pred (8) := by
  unfold target_pred
  let H : Finset ℕ := {0, 2, 6, 8}
  have hc : H.card = 4 := by decide
  refine ⟨H,hc,by decide,?_,?_⟩
  ·
    intro h hh
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> norm_num
  ·
    intro p hp
    by_cases hbig : 4 < p
    · exact lt_of_le_of_lt Finset.card_image_le (by change H.card < p; simpa only [hc] using hbig)
    · have hmin := hp.two_le
      interval_cases p <;> first | decide | norm_num at hp

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
