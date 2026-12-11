import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-natural-proof-largeness-count/ -/



/-!
# Razborov–Rudich Largeness Density Counting Bound
CrowdSharp Structural Lemma `lemma-pnp-natural-proof-largeness-count` (P vs. NP Buildup — `summit-pnp-three-barriers-williams`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-natural-proof-largeness-count`. -/
def pnp_natural_proof_largeness_count : Prop :=
  ∀ (n k P : ℕ), k ≤ 2 ^ n →
    (P : ℝ) / ((2 : ℝ) ^ (2 ^ n)) ≥ (2 : ℝ) ^ (-(k : ℤ)) →
    (P : ℝ) ≥ (2 : ℝ) ^ (2 ^ n - k)

theorem target_lemma : pnp_natural_proof_largeness_count := by
  intro n k P hk hP
  have hpos : (0 : ℝ) < 2 ^ (2 ^ n) := pow_pos (by norm_num) _
  have hmul := (le_div_iff₀ hpos).mp hP
  calc
    (2 : ℝ) ^ (2 ^ n - k) = (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (2 ^ n) := by
      rw [← zpow_natCast (2 : ℝ) (2 ^ n - k), ← zpow_natCast (2 : ℝ) (2 ^ n),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), Int.ofNat_sub hk]
      congr 1
      omega
    _ ≤ (P : ℝ) := hmul

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
