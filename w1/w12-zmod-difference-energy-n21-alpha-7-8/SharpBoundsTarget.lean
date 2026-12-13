import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-zmod-difference-energy-n21-alpha-7-8/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-zmod-difference-energy-n21-alpha-7-8` — Additive Combinatorics · Cyclic Additive Energy):
    Cyclic Group ℤ/21ℤ Difference-Convolution Additive Energy Floor at Zero-Mass α = 7/8.
    Exact minimum cyclic difference-convolution energy E_-(f) ≥ β² + (1−β)²/(21−1) = 19336621/32768000 on ℤ/21ℤ when f(0) ≥ 7/8, strictly exceeding the diagonal/uniform floor 962361/1638400. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (f : ZMod 21 → ℝ),
    (∀ x : ZMod 21, 0 ≤ f x) →
    (∑ x : ZMod 21, f x) = 1 →
    ((7 : ℝ) / (8 : ℝ)) ≤ f 0 →
    C ≤ (∑ d : ZMod 21, (∑ x : ZMod 21, f x * f (x - d)) ^ 2)

theorem target_bound : target_pred (19336621/32768000) := by
  refine ⟨by norm_num, ?_⟩
  intro f _ hmass hzero
  have hcard : ((Finset.univ : Finset (ZMod 21)).erase 0).card = 20 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hfloor (g : ZMod 21 → ℝ) (q : ℝ) (hq : (1 / 21 : ℝ) ≤ q)
      (hg : q ≤ g 0) (hs : (∑ x : ZMod 21, g x) = 1) :
      q^2 + (1-q)^2 / 20 ≤ ∑ x : ZMod 21, (g x)^2 := by
    have htail := Finset.sum_mul_sq_le_sq_mul_sq ((Finset.univ : Finset (ZMod 21)).erase 0)
      (fun _ : ZMod 21 => (1 : ℝ)) g
    simp only [one_mul, one_pow, Finset.sum_const, hcard, nsmul_eq_mul, mul_one,
      Nat.cast_ofNat] at htail
    have hsum := Finset.sum_erase_add Finset.univ g (Finset.mem_univ 0)
    rw [hs] at hsum
    have htailMass : (∑ x ∈ (Finset.univ : Finset (ZMod 21)).erase 0, g x) = 1-g 0 := by
      linarith only [hsum]
    rw [htailMass] at htail
    have hsumSq := Finset.sum_erase_add Finset.univ (fun x : ZMod 21 => (g x)^2)
      (Finset.mem_univ 0)
    have hmono := mul_nonneg (sub_nonneg.mpr hg)
      (show 0 ≤ (21 : ℝ)*(g 0 + q) - 2 by linarith only [hg, hq])
    nlinarith only [htail, hmono, hsumSq]
  let A (d : ZMod 21) : ℝ := ∑ x : ZMod 21, f x * f (x-d)
  have hshift (x : ZMod 21) : (∑ d : ZMod 21, f (x-d)) = ∑ d : ZMod 21, f d :=
    by
      let e : ZMod 21 ≃ ZMod 21 :=
        ⟨fun d => x-d, fun d => x-d, sub_sub_cancel x, sub_sub_cancel x⟩
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hA : (∑ d : ZMod 21, A d) = 1 := by
    dsimp only [A]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hshift, hmass, mul_one]
  have hA0 : (981/1280 : ℝ) ≤ A 0 := by
    dsimp only [A]
    simp only [sub_zero, ← pow_two]
    have hb := hfloor f (7/8 : ℝ) (by norm_num) hzero hmass
    norm_num at hb
    exact hb
  have hE := hfloor A (981/1280 : ℝ) (by norm_num) hA0 hA
  norm_num at hE
  exact hE

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
