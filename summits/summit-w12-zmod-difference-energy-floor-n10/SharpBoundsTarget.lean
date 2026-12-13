import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w12-zmod-difference-energy-floor-n10`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w12-zmod-difference-energy-floor-n10/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w12-zmod-difference-energy-floor-n10`, `S-2208`):
    Cyclic Group ℤ/10ℤ Autocorrelation Difference-Energy Lower Bound at Zero-Mass α = 1/2.
    Proves the sharp cyclic autocorrelation additive-energy lower bound E_-(f) ≥ 197/1458 on ℤ/10ℤ under zero-mode concentration f(0) ≥ 1/2.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w12-zmod-difference-energy-floor-n10/`. -/
def target_conjecture : Prop :=
  ∀ (f : ZMod 10 → ℝ),
    (∀ x : ZMod 10, 0 ≤ f x) →
    (∑ x : ZMod 10, f x) = 1 →
    ((1 : ℝ) / (2 : ℝ)) ≤ f 0 →
    ((197 : ℝ) / (1458 : ℝ)) ≤ (∑ d : ZMod 10, (∑ x : ZMod 10, f x * f (x - d)) ^ 2)

theorem target_theorem : target_conjecture := by
  intro f hf hsum hhalf
  let c (d : ZMod 10) := ∑ x : ZMod 10, f x * f (x - d)
  change (197 / 1458 : ℝ) ≤ ∑ d : ZMod 10, c d ^ 2
  have hc0 : c 0 = ∑ x : ZMod 10, f x ^ 2 := by
    simp only [c, sub_zero, pow_two]
  have hc : (∑ d : ZMod 10, c d) = 1 := by
    change (∑ d : ZMod 10, ∑ x : ZMod 10, f x * f (x - d)) = 1
    rw [Finset.sum_comm]
    have hshift (x : ZMod 10) : ∑ d : ZMod 10, f (x - d) = 1 := by
      let e : ZMod 10 ≃ ZMod 10 :=
        ⟨fun d => x - d, fun d => x - d, fun d => sub_sub_cancel _ _, fun d => sub_sub_cancel _ _⟩
      exact (e.sum_comp f).trans hsum
    simp only [← Finset.mul_sum, hshift, mul_one, hsum]
  let S : Finset (ZMod 10) := Finset.univ.erase 0
  have hcard : S.card = 9 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have bound (g : ZMod 10 → ℝ) (hg : ∑ x : ZMod 10, g x = 1) :
      g 0 ^ 2 + (1 - g 0) ^ 2 / 9 ≤ ∑ x : ZMod 10, g x ^ 2 := by
    have hrest : (∑ x ∈ S, g x) + g 0 = 1 :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ 0)).trans hg
    have he : (∑ x ∈ S, g x ^ 2) + g 0 ^ 2 = ∑ x : ZMod 10, g x ^ 2 :=
      Finset.sum_erase_add _ _ (Finset.mem_univ 0)
    have hs := sq_sum_le_card_mul_sum_sq (s := S) (f := g)
    have hr : (∑ x ∈ S, g x) = 1 - g 0 := by linarith only [hrest]
    rw [hr, hcard] at hs
    push_cast at hs
    linarith only [hs, he]
  have hmin : (5 / 18 : ℝ) ≤ c 0 := by
    rw [hc0]
    have he := bound f hsum
    have hm := mul_nonneg (sub_nonneg.mpr hhalf) (show 0 ≤ 10 * f 0 + 3 by linarith only [hhalf])
    nlinarith only [he, hm]
  have he := bound c hc
  have hp := mul_nonneg (sub_nonneg.mpr hmin) (show 0 ≤ 90 * c 0 + 7 by linarith only [hmin])
  nlinarith only [he, hp]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
