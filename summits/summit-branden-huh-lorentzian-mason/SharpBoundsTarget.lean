import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-branden-huh-lorentzian-mason/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds.Summits

/-- Landmark Formalization Summit — Brändén–Huh Lorentzian Polynomials & Ultra-Log-Concavity of Mason's Conjecture (`summit-branden-huh-lorentzian-mason`):
    Petter Brändén and June Huh (Annals of Mathematics, 2020) introduced Lorentzian polynomials — unifying M-convex supports and Hessian signature (1, n−1) — and proved Mason's strongest ultra-log-concavity conjecture I_k² ≥ ((k+1)/k)·((n−k+1)/(n−k))·I_{k−1} I_{k+1} for independent sets of every matroid. -/
def target_conjecture : Prop :=
  ∀ (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
    (a * c ≤ b ^ 2 ↔ 0 ≤ (2 * b) ^ 2 - 4 * a * c)

end SharpBounds.Summits

namespace SharpBounds

abbrev target_conjecture : Prop := SharpBounds.Summits.target_conjecture

theorem target_theorem : target_conjecture := by
  intro a b c ha hb hc
  constructor <;> intro h <;> nlinarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
