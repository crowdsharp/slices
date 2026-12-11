import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b39-beal-mod7-sixth-power-sumset-cap/ (exclude .lake/) -/


namespace SharpBounds

/-- Mod-7 Sixth-Power Sumset Cardinality #{(a⁶ + b⁶) mod 7 : a, b ∈ 𝔽₇} ≤ C (`|{(a^6 + b^6) % 7 : a, b in [0, 6]}| <= C  (sharp size = 3: {0, 1, 2})`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.range 7 ×ˢ Finset.range 7).image (fun ab => (ab.1 ^ 6 + ab.2 ^ 6) % 7)).card : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (3) := by
  have h : ((Finset.range 7 ×ˢ Finset.range 7).image
    (fun ab => (ab.1 ^ 6 + ab.2 ^ 6) % 7)).card = 3 := by decide
  change (↑((Finset.range 7 ×ˢ Finset.range 7).image
    (fun ab => (ab.1 ^ 6 + ab.2 ^ 6) % 7)).card : ℝ) ≤ 3
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
