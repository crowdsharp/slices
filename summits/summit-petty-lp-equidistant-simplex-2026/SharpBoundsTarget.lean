/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-petty-lp-equidistant-simplex-2026`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-petty-lp-equidistant-simplex-2026/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Petty–Kusner Equidistant Simplex & Euclidean Affine-Independence Theorem (2026 L_p Extension) (`summit-petty-lp-equidistant-simplex-2026`):
    Every d-dimensional Euclidean / L_p (2 ≤ p ≤ 4) space contains an equilateral set of d + 1 unit-distance points, and every equilateral subset in ℝ^d is affinely independent so its size never exceeds d + 1.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-petty-lp-equidistant-simplex-2026/`. -/
def target_conjecture : Prop :=
  ∀ (d m : ℕ) (pts : Fin m → Fin d → ℝ),
    1 ≤ m →
    (∀ i j : Fin m, i ≠ j → ∑ k : Fin d, (pts i k - pts j k) ^ 2 = 1) →
    m ≤ d + 1

/- Reuses ChubbyChaCha’s CrowdSharp Schoenberg squared-distance identity. -/
private def squaredDistanceIdentitySpec : Prop :=
  ∀ (d m : ℕ) (pts : Fin m → Fin d → ℝ) (c : Fin m → ℝ),
    (∑ i : Fin m, c i = 0) →
    (∑ i : Fin m, ∑ j : Fin m, c i * c j * (∑ k : Fin d, (pts i k - pts j k) ^ 2)) =
      -2 * (∑ k : Fin d, (∑ i : Fin m, c i * pts i k) ^ 2)

private theorem rotateSum {m d : ℕ} (f : Fin m → Fin m → Fin d → ℝ) :
    (∑ i,∑ j,∑ k,f i j k) = ∑ k,∑ i,∑ j,f i j k := by
  calc
    _ = ∑ i,∑ k,∑ j,f i j k := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

private theorem squaredDistanceIdentity : squaredDistanceIdentitySpec := by
  intro d m pts c hc
  have coord (u : Fin m → ℝ) : (∑ i,∑ j,c i*c j*(u i-u j)^2) = -2*(∑ i,c i*u i)^2 := by
    have e (i j) : c i*c j*(u i-u j)^2 = (c i*u i^2)*c j + c i*(c j*u j^2) - (2*(c i*u i))*(c j*u j) := by ring
    simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,hc]
    ring
  simp_rw [Finset.mul_sum]
  rw [rotateSum]
  simp_rw [fun k => coord (fun i => pts i k)]

theorem target_theorem : target_conjecture := by
  intro d m pts hm hdist
  classical
  have hA : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_of_fintype]
    intro c hc hv
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ c pts hc (0 : Fin d → ℝ),
      Finset.weightedVSubOfPoint_apply] at hv
    have hcoord (k : Fin d) : ∑ i, c i * pts i k = 0 := by
      have h := congrFun hv k
      simpa only [vsub_eq_sub, sub_zero, Finset.sum_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] using h
    have hS := squaredDistanceIdentity d m pts c hc
    change (∑ i, ∑ j, c i * c j * (∑ k, (pts i k - pts j k)^2)) = _ at hS
    simp_rw [hcoord, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, mul_zero] at hS
    have hrow (i : Fin m) :
        (∑ j, c i * c j * (∑ k, (pts i k - pts j k)^2)) = -(c i)^2 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero,
        mul_zero, add_zero]
      have hsum : (∑ j ∈ Finset.univ.erase i, c j) = -c i := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hc
        linarith
      calc
        _ = ∑ j ∈ Finset.univ.erase i, c i * c j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hdist i j (Finset.mem_erase.mp hj).1.symm, mul_one]
        _ = _ := by rw [← Finset.mul_sum, hsum]; ring
    simp_rw [hrow, Finset.sum_neg_distrib, neg_eq_zero] at hS
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j))).mp hS i (Finset.mem_univ i)
    nlinarith
  have hdim := hA.card_le_finrank_succ
  have hb : Module.finrank ℝ (vectorSpan ℝ (Set.range pts)) ≤ Module.finrank ℝ (Fin d → ℝ) :=
    Submodule.finrank_le _
  simpa [Module.finrank_pi] using hdim.trans (Nat.add_le_add_right hb 1)

#print axioms target_theorem

end SharpBounds
