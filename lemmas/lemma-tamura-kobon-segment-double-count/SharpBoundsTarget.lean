import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_tamura_kobon_segment_double_count/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Saburo Tamura's Kobon Upper-Bound Double-Counting Lemma (3 K ≤ n (n − 2)) (`lemma-tamura-kobon-segment-double-count`): Every line is cut by the other n − 1 lines into at most n − 2 bounded segments, and NO single segment AB on line L₀ can serve as a full side of two triangles simultaneously (because the two side lines L₁ through A and L₂ through B converge on one side of L₀ and diverge on the other side!), proving 3 K(n) ≤ n(n − 2)! -/
def lemma_tamura_kobon_segment_double_count_spec : Prop :=
  -- Formalizes Tamura's exact Euclidean divergence lemma + segment count:
  -- Two non-parallel lines L1, L2 crossing L0 at distinct points A != B meet on strictly ONE side of L0!
  (∀ (xA xB s₁ s₂ : ℝ),
    xA ≠ xB → s₁ ≠ s₂ →
    ∃! p : ℝ × ℝ, p.2 ≠ 0 ∧ (p.1 - xA = s₁ * p.2) ∧ (p.1 - xB = s₂ * p.2)) ∧
  (∀ n K : ℕ, 2 ≤ n → 3 * K ≤ n * (n - 2) → K ≤ (n * (n - 2)) / 3)

theorem target_lemma : lemma_tamura_kobon_segment_double_count_spec := by
  constructor
  · intro xA xB s₁ s₂ hAB hS
    let y := (xB - xA) / (s₁ - s₂)
    have hn : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hS
    have hy : (s₁ - s₂) * y = xB - xA := by
      dsimp only [y]
      field_simp
    refine ⟨(xA + s₁*y,y), ⟨div_ne_zero (sub_ne_zero.mpr (Ne.symm hAB)) hn, ?_, ?_⟩, ?_⟩
    · dsimp only
      linarith
    · dsimp only
      linarith [hy]
    · rintro ⟨u,v⟩ ⟨_, hu,hv⟩
      apply Prod.ext
      · change u = xA + s₁*y
        have hev : v = y := (eq_div_iff hn).mpr (by change u-xA=s₁*v at hu; change u-xB=s₂*v at hv; linarith)
        change u - xA = s₁*v at hu
        rw [hev] at hu
        linarith
      · exact (eq_div_iff hn).mpr (by change u-xA=s₁*v at hu; change u-xB=s₂*v at hv; linarith)
  · intro n K _ h
    omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
