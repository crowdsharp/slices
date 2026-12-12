import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pa/b72-padic-kummer-carry-p2/ (exclude .lake/) -/


namespace SharpBounds

/-- Kummer's carry theorem corollary: `2 ∣ Nat.choose (2 * n) n` so `v₂(C(2n, n)) ≥ C` for all `n ≥ 1` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → C ≤ (padicValNat 2 (Nat.choose (2 * n) n) : ℝ)

theorem target_bound : target_pred (1) := by
  intro n hn
  have hd : 2 ∣ (2*n).choose n := Nat.two_dvd_centralBinom_of_one_le hn
  have hp : ((2*n).choose n) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [Nat.padicValNat_def]
  exact_mod_cast one_le_multiplicity_of_dvd (p := 2) hp hd

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
