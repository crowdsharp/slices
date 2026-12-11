import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-williams-superpoly-savings-beats-poly/ -/




/-!
# Williams Algorithmic Method: 2^(n - n^ε) Beats 2^n / n^c Eventually
CrowdSharp Structural Lemma `lemma-pnp-williams-superpoly-savings-beats-poly` (P vs. NP Buildup — `summit-pnp-three-barriers-williams`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-williams-superpoly-savings-beats-poly`. -/
def pnp_williams_superpoly_savings_beats_poly : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, n ≥ N → ((n : ℝ) ^ c) ≤ (2 : ℝ) ^ ((n : ℝ) / 2)

theorem target_lemma : pnp_williams_superpoly_savings_beats_poly := by
  intro c
  let r := (2 : ℝ) ^ (1 / 2 : ℝ)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt c hr
  have he := (tendsto_order.1 hlim).2 1 zero_lt_one
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 he
  refine ⟨N, fun n hn => ?_⟩
  have hsmall := (div_lt_one (pow_pos (zero_lt_one.trans hr) n)).1 (hN n hn)
  have heq : r ^ n = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    change ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ n = _
    rw [← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    ring
  exact (hsmall.le.trans_eq heq)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
