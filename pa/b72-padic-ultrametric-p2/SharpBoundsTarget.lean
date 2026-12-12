import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pa/b72-padic-ultrametric-p2/ (exclude .lake/) -/


namespace SharpBounds

/-- 2-adic ultrametric valuation bound: `C * min (v2 a) (v2 b) ≤ v2 (a + b)` for `a, b ≥ 1` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    C * min (padicValNat 2 a : ℝ) (padicValNat 2 b : ℝ) ≤ (padicValNat 2 (a + b) : ℝ)

theorem target_bound : target_pred (1) := by
  intro a b ha hb
  simp only [Nat.padicValNat_def]
  let k := min (multiplicity 2 a) (multiplicity 2 b)
  have hA : 2 ^ k ∣ a := (multiplicity_dvd_iff_le (by omega)).mpr (min_le_left _ _)
  have hB : 2 ^ k ∣ b := (multiplicity_dvd_iff_le (by omega)).mpr (min_le_right _ _)
  have h : k ≤ multiplicity 2 (a+b) := (multiplicity_dvd_iff_le (by omega)).mp (dvd_add hA hB)
  rw [one_mul, ← Nat.cast_min]
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
