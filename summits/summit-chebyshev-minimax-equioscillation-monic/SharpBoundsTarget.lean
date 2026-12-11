/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-chebyshev-minimax-equioscillation-monic`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-chebyshev-minimax-equioscillation-monic/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Chebyshev Monic Minimax 2^{1−n} Theorem & (n + 1)-Point Equioscillation Lower Bound (`summit-chebyshev-minimax-equioscillation-monic`):
    Pafnuty Chebyshev (1854) proved that among ALL monic real polynomials P(x) = xⁿ + a_{n−1} x^{n−1} + … + a₀ of degree n ≥ 1, the scaled Chebyshev polynomial 2^{1−n} T_n(x) UNIQUELY minimizes max_{x ∈ [−1, 1]} |P(x)| at exactly 2^{1−n}!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-chebyshev-minimax-equioscillation-monic/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ P : Polynomial ℝ, P.Monic → P.natDegree = n →
      ∃ x : ℝ, -1 ≤ x ∧ x ≤ 1 ∧ (2 : ℝ) ^ (1 - (n : ℤ)) ≤ |P.eval x|

theorem target_theorem : target_conjecture := by
  intro n hn P hmon hdeg
  by_contra! h
  let c : ℝ := 2 ^ (n - 1)
  have hc : 0 < c := by positivity
  let Q := Polynomial.C c * P
  have hQdeg : Q.degree ≤ n := by
    rw [show Q = Polynomial.C c * P from rfl, Polynomial.degree_C_mul hc.ne']
    exact P.degree_le_natDegree.trans (by rw [hdeg])
  have hQcoeff : Q.coeff n = 2 ^ (n - 1) := by
    dsimp only [Q]
    rw [Polynomial.coeff_C_mul, ← hdeg]
    change c * P.leadingCoeff = _
    rw [hmon, mul_one, hdeg]
  have hscale : (2 : ℝ) ^ (1 - (n : ℤ)) = c⁻¹ := by
    rw [show 1 - (n : ℤ) = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hQ (x : ℝ) (hx : x ∈ Set.Icc (-1) 1) : |Q.eval x| < 1 := by
    have hp := h x hx.1 hx.2
    rw [hscale] at hp
    have hs := mul_lt_mul_of_pos_left hp hc
    rw [mul_inv_cancel₀ hc.ne'] at hs
    simpa only [Q, Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos hc] using hs
  have hT := (Polynomial.Chebyshev.coeff_eq_iff_of_forall_abs_le_one hQdeg
    (fun x hx => (hQ x hx).le)).mp hQcoeff
  have hbad := hQ 1 (by norm_num)
  rw [hT, Polynomial.Chebyshev.T_eval_one, abs_one] at hbad
  exact (lt_irrefl _ hbad)

end SharpBounds

#print axioms SharpBounds.target_theorem
