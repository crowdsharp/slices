import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b50-bernstein-trig-deg2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Bernstein's Trigonometric Inequality (degree 2):
    if `|a0 + a1 cos θ + b1 sin θ + a2 cos(2θ) + b2 sin(2θ)| ≤ M` for all `θ`, then `|T'(θ)| ≤ C · M` (sharp `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (a0 a1 b1 a2 b2 M : ℝ),
    0 ≤ M →
    (∀ θ : ℝ, |a0 + a1 * Real.cos θ + b1 * Real.sin θ + a2 * Real.cos (2 * θ) + b2 * Real.sin (2 * θ)| ≤ M) →
    ∀ θ : ℝ, |-a1 * Real.sin θ + b1 * Real.cos θ - 2 * a2 * Real.sin (2 * θ) + 2 * b2 * Real.cos (2 * θ)| ≤ C * M

theorem target_bound : target_pred (2) := by
  intro a0 a1 b1 a2 b2 M _ h θ
  let T (x : ℝ) := a0+a1*Real.cos x+b1*Real.sin x+a2*Real.cos (2*x)+b2*Real.sin (2*x)
  let A := -a1*Real.sin θ+b1*Real.cos θ
  let B := -a2*Real.sin (2*θ)+b2*Real.cos (2*θ)
  let r := Real.pi/4
  let s := Real.sin r
  let D (x : ℝ) := T (θ+x)-T (θ-x)
  have hD (x : ℝ) : D x = 2*Real.sin x*A + 2*Real.sin (2*x)*B := by
    dsimp only [D,T,A,B]
    rw [show 2*(θ+x)=2*θ+2*x by ring, show 2*(θ-x)=2*θ-2*x by ring]
    simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    ring
  have hD1 : D r = 2*s*A + 2*B := by
    rw [hD, show 2*r = Real.pi/2 by dsimp only [r]; ring, Real.sin_pi_div_two, mul_one]
  have hD2 : D (Real.pi-r) = 2*s*A - 2*B := by
    rw [hD, Real.sin_pi_sub, show 2*(Real.pi-r) = Real.pi/2+Real.pi by dsimp only [r]; ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
    ring
  have hsq : s^2 = 1/2 := by
    simp only [s,r,Real.sin_pi_div_four,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have h1 : 0 ≤ (1+s)/2 := by
    have := Real.neg_one_le_sin r
    change -1 ≤ s at this
    linarith
  have h2 : 0 ≤ (1-s)/2 := by
    have := Real.sin_le_one r
    change s ≤ 1 at this
    linarith
  have hd (x : ℝ) : |D x| ≤ 2*M := by
    dsimp only [D]
    rw [sub_eq_add_neg]
    calc
      _ ≤ |T (θ+x)| + |-T (θ-x)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg]; linarith [h (θ+x),h (θ-x)]
  have htel : A+2*B = ((1+s)/2)*D r + ((1-s)/2)*(-D (Real.pi-r)) := by
    rw [hD1,hD2]
    calc
      _ = A * (2*s^2) + 2*B := by rw [hsq]; ring
      _ = _ := by ring
  rw [show -a1*Real.sin θ + b1*Real.cos θ - 2*a2*Real.sin (2*θ) +
    2*b2*Real.cos (2*θ) = A+2*B by dsimp only [A,B]; ring]
  rw [htel]
  calc
    _ ≤ |((1+s)/2)*D r| + |((1-s)/2)*(-D (Real.pi-r))| := abs_add_le _ _
    _ ≤ ((1+s)/2)*(2*M) + ((1-s)/2)*(2*M) := by
      rw [abs_mul,abs_mul,abs_of_nonneg h1,abs_of_nonneg h2,abs_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left (hd r) h1) (mul_le_mul_of_nonneg_left (hd (Real.pi-r)) h2)
    _ = _ := by ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
