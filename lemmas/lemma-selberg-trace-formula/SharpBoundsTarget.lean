import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-selberg-trace-formula/ -/



namespace CrowdSharp.Lemmas

/-- Positivity of the hyperbolic geodesic weight log(N) / (N^{1/2} - N^{-1/2}) for every norm N > 1. -/
def selberg_geodesic_weight_pos_spec : Prop :=
  ∀ N : ℝ, 1 < N →
    0 < Real.log N / (Real.sqrt N - 1 / Real.sqrt N)

theorem target_lemma : selberg_geodesic_weight_pos_spec := by
  intro N hN
  have h : 1 < Real.sqrt N := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hN
  have hs : 0 < Real.sqrt N := zero_lt_one.trans h
  have hdiv : 1/Real.sqrt N < 1 := (div_lt_one hs).mpr h
  exact div_pos (Real.log_pos hN) (sub_pos.mpr (hdiv.trans h))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
