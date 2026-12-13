/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-alon-combinatorial-nullstellensatz`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-alon-combinatorial-nullstellensatz/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Nullstellensatz

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Alon's Combinatorial Nullstellensatz Nonvanishing Grid-Evaluation Theorem (`summit-alon-combinatorial-nullstellensatz`):
    If a multivariate polynomial P ∈ ℝ[x₁..x_n] of total degree ∑_{i=1}^n t_i has a non-zero coefficient on the monomial x₁^{t₁} ⋯ x_n^{t_n}, then on any Cartesian grid S₁ × ⋯ × S_n with |S_i| = t_i + 1 there exists s ∈ S₁ × ⋯ × S_n with P(s) ≠ 0!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-alon-combinatorial-nullstellensatz/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ) (S : Fin n → Finset ℝ),
    P.totalDegree ≤ (∑ i : Fin n, t i) →
    P.coeff (Finsupp.equivFunOnFinite.symm t) ≠ 0 →
    (∀ i : Fin n, t i < (S i).card) →
    ∃ s : Fin n → ℝ, (∀ i : Fin n, s i ∈ S i) ∧ MvPolynomial.eval s P ≠ 0

theorem target_theorem : target_conjecture := by
  intro n t P S hd hc hS
  let a : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm t
  have ha (i : Fin n) : a i = t i := by simp [a]
  have hdeg : a.degree = ∑ i, t i := by
    rw [Finsupp.degree_eq_sum]
    simp only [ha]
  have he : P.totalDegree = a.degree := le_antisymm
    (by rw [hdeg]; exact hd) (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc))
  exact MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero P a hc he S
    (fun i => by simpa only [ha] using hS i)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
