import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.pnp_ov_quadratic_beats_subquadratic : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : pnp_ov_quadratic_beats_subquadratic := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pnp-ov-quadratic-beats-subquadratic`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-ov-quadratic-beats-subquadratic/ (exclude .lake/) -/




/-!
# Fine-Grained SETH/OV: Quadratic N² Dominates N^(2-ε) for Large N
CrowdSharp Structural Lemma `lemma-pnp-ov-quadratic-beats-subquadratic` (P vs. NP Buildup — `summit-fine-grained-seth-apsp-3sum`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-ov-quadratic-beats-subquadratic`. -/
def pnp_ov_quadratic_beats_subquadratic : Prop :=
  ∀ ε C : ℝ, 0 < ε → ε < 2 → 0 < C →
    ∃ N : ℕ, ∀ n : ℕ, n ≥ N → C * ((n : ℝ) ^ (2 - ε)) < (n : ℝ) ^ (2 : ℕ)

theorem target_lemma : pnp_ov_quadratic_beats_subquadratic := by
  intro ε C hε _ _
  have htail : ∀ᶠ x : ℝ in Filter.atTop, C < x ^ ε :=
    (tendsto_rpow_atTop hε).eventually (Filter.eventually_gt_atTop C)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp htail
  obtain ⟨N, hN⟩ := exists_nat_gt (max T 1)
  refine ⟨N, ?_⟩
  intro n hn
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < (n : ℝ) := lt_of_lt_of_le
    (zero_lt_one.trans ((le_max_right T 1).trans_lt hN)) hnR
  have hc : C < (n : ℝ) ^ ε := hT _ ((le_max_left T 1).trans (hN.le.trans hnR))
  calc
    _ < (n : ℝ) ^ ε * (n : ℝ) ^ (2 - ε) := mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos hx _)
    _ = (n : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_add hx, show ε + (2 - ε) = 2 by ring]
      exact Real.rpow_two _

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
