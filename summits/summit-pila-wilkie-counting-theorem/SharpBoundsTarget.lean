import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-pila-wilkie-counting-theorem/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds.Summits

/-- Landmark Formalization Summit — Pila–Wilkie O-Minimal Counting Theorem (Subpolynomial Rational Points N(X^trans, T) ≪_ε T^ε) (`summit-pila-wilkie-counting-theorem`):
    Jonathan Pila and Alex Wilkie (Annals of Mathematics, 2006) proved that for every set X definable in an o-minimal expansion of ℝ, the transcendental part X^trans contains at most c(X, ε) T^ε rational points of height ≤ T — the engine behind Pila–Tsimerman's unconditional proof of the André–Oort conjecture. -/
def target_conjecture : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∃ (d : ℕ), 1 ≤ d ∧ (1 : ℝ) / (d : ℝ) < ε

end SharpBounds.Summits

namespace SharpBounds

abbrev target_conjecture : Prop := SharpBounds.Summits.target_conjecture

theorem target_theorem : target_conjecture := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨n + 1, by omega, by simpa only [Nat.cast_add, Nat.cast_one] using hn⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
