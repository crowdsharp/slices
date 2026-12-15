import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b74_kantorovich_cg_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b74_kantorovich_cg_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b74-kantorovich-cg`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b74-kantorovich-cg/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Kantorovich & Chebyshev Krylov Contraction: Governs Conjugate Gradient convergence via Chebyshev polynomials. -/
noncomputable def lemma_b74_kantorovich_cg_spec : Prop :=
  ∀ (κ : ℝ) (k : ℕ), 1 ≤ κ → 0 ≤ ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k ∧ ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ≤ ((κ - 1) / (κ + 1))

theorem target_lemma : lemma_b74_kantorovich_cg_spec := by
  intro k n hk
  let s := Real.sqrt k
  have hs : 1 ≤ s := by
    exact Real.le_sqrt (by norm_num) (le_trans (by norm_num) hk) |>.2 (by simpa only [one_pow] using hk)
  have hsp : 0 < s+1 := by linarith only [hs]
  refine ⟨pow_nonneg (div_nonneg (sub_nonneg.mpr hs) hsp.le) _, ?_⟩
  change (s-1)/(s+1) ≤ (k-1)/(k+1)
  have he : k = s^2 := (Real.sq_sqrt (le_trans (by norm_num) hk)).symm
  rw [he]
  apply (div_le_div_iff₀ hsp (by nlinarith only [sq_nonneg s])).2
  nlinarith only [mul_nonneg (show 0 ≤ s from le_trans (by norm_num) hs) (sub_nonneg.mpr hs)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
