import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_bulow_klemperer_giveaway_simplex_bound/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bulow–Klemperer Free-Fallback Simplex Dominance (max_{1 ≤ i ≤ N+1} φ_i ≥ max(0, max_{1 ≤ i ≤ N} φ_i) + 1_{max ≤ 0} · φ_{N+1}) (`lemma-bulow-klemperer-giveaway-simplex-bound`): Proves the 2-line algebraic heart of Bulow & Klemperer (1996): on every realization (φ₁,…,φ_{N+1}), the maximum over all N + 1 virtual values dominates the N-bidder optimal truncated virtual value max(0, max_{1..N} φ_i) plus the fallback giveaway indicator 1_{max_{1..N} φ_i < 0} · φ_{N+1} (whose expectation vanishes by independence since E[φ_{N+1}] = 0!). -/
def lemma_bulow_klemperer_giveaway_simplex_bound_spec : Prop :=
  ∀ (mN phiLast : ℝ),
    max mN phiLast ≥ max 0 mN + (if mN < 0 then phiLast else 0)

private lemma giveaway_bound (mN phiLast : ℝ) :
    max 0 mN + (if mN < 0 then phiLast else 0) ≤ max mN phiLast := by
  by_cases h : mN < 0
  · rw [ite_eq_left h, max_eq_left h.le, zero_add]
    exact le_max_right _ _
  · rw [ite_eq_right h, max_eq_right (le_of_not_gt h), add_zero]
    exact le_max_left _ _

theorem target_lemma : lemma_bulow_klemperer_giveaway_simplex_bound_spec := by
  exact giveaway_bound

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
