import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w12-calibrated-wardrop-congestion-poa-ratio-9`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w12-calibrated-wardrop-congestion-poa-ratio-9/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w12-calibrated-wardrop-congestion-poa-ratio-9`, `S-2259`):
    Calibrated Wardrop All-n Affine Congestion Price of Anarchy Theorem (Slope Ratio β = 9).
    Establishes the exact calibrated Wardrop Price of Anarchy PoA = 4(9+1)/(3·9+4) = 40/31 < 4/3 across all n-link affine congestion networks with congestion ratio ≤ 9.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w12-calibrated-wardrop-congestion-poa-ratio-9/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (a b x y : Fin n → ℝ),
    (∀ e : Fin n, 0 ≤ a e ∧ 0 ≤ b e ∧ 0 ≤ x e ∧ 0 ≤ y e ∧ b e * x e ≤ (9 : ℝ) * a e) →
    (∑ e : Fin n, (a e + b e * x e) * x e) ≤ (∑ e : Fin n, (a e + b e * x e) * y e) →
    (∑ e : Fin n, (a e + b e * x e) * x e) ≤ ((40 : ℝ) / (31 : ℝ)) * (∑ e : Fin n, (a e + b e * y e) * y e)

theorem target_theorem : target_conjecture := by
  intro n a b x y h hwardrop
  have pointwise (e : Fin n) :
      (a e + b e * x e) * y e ≤
        (a e + b e * y e) * y e + (9 / 40 : ℝ) * ((a e + b e * x e) * x e) := by
    obtain ⟨ha, hb, hx, hy, hβ⟩ := h e
    have hs := mul_nonneg hb (sq_nonneg (2 * y e - x e))
    have ht := mul_nonneg (sub_nonneg.mpr hβ) hx
    nlinarith only [hs, ht]
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun e _ => pointwise e)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  linarith only [hwardrop, total]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
