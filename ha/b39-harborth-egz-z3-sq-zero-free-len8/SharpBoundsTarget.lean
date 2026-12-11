module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b39-harborth-egz-z3-sq-zero-free-len8/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximum Length L ≥ C of a 3-Term Zero-Sum-Free Sequence in ℤ₃² (s(ℤ₃²) − 1 = 8) (`exists seq : Fin L -> Z_3^2 with no i<j<k summing to (0,0) mod 3, L >= C  (sharp max = 8 via doubled 4-cap)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (L : ℕ) (f : ℕ → ℕ × ℕ), (∀ i < L, (f i).1 < 3 ∧ (f i).2 < 3) ∧ (∀ i j k : ℕ, i < j ∧ j < k ∧ k < L → ¬ (((f i).1 + (f j).1 + (f k).1) % 3 = 0 ∧ ((f i).2 + (f j).2 + (f k).2) % 3 = 0)) ∧ C ≤ (L : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (6) := by
  unfold target_pred
  let f (i : ℕ) : ℕ × ℕ := (i / 4 % 2, i / 2 % 2)
  refine ⟨8,f,?_,?_,by norm_num⟩
  · intro i hi
    exact ⟨(Nat.mod_lt _ (by decide : 0 < 2)).trans (by decide), (Nat.mod_lt _ (by decide : 0 < 2)).trans (by decide)⟩
  · intro i j k h
    have check : ∀ a b c : Fin 8, a.val < b.val → b.val < c.val →
        ¬ (( (f a.val).1 + (f b.val).1 + (f c.val).1 ) % 3 = 0 ∧
           ( (f a.val).2 + (f b.val).2 + (f c.val).2 ) % 3 = 0) := by decide
    exact check ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,h.2.2⟩ h.1 h.2.1

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
