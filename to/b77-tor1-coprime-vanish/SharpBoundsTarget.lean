import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under to/b77-tor1-coprime-vanish/ (exclude .lake/) -/


namespace SharpBounds

/-- Triviality of `Tor₁^ℤ(ℤ/7ℤ, ℤ/11ℤ)`: `Nat.gcd 7 11 = 1 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let tors := (Finset.univ : Finset (ZMod 7)).filter (fun x => (11 : ℕ) • x = 0)
  (tors.card : ℝ) ≤ C

theorem target_bound : target_pred (1) := by
  have h : ((Finset.univ : Finset (ZMod 7)).filter (fun x => (11 : ℕ) • x = 0)).card = 1 := rfl
  change (((Finset.univ : Finset (ZMod 7)).filter
    (fun x => (11 : ℕ) • x = 0)).card : ℝ) ≤ 1
  rw [h]
  exact le_rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
