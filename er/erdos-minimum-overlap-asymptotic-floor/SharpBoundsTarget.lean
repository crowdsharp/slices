import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ErdosMinimumOverlapAsymptoticFloor (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ErdosMinimumOverlapAsymptoticFloor (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/erdos-minimum-overlap-asymptotic-floor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Erdős Minimum Overlap Asymptotic Constant Lower Bound (lim_{n→∞} M(n) / n ≥ C) (`erdos-minimum-overlap-asymptotic-floor`):
    Certified constant C > 0 such that for every ε > 0 and all sufficiently large n, every n-element subset A ⊆ Fin(2n) induces at least (C − ε)n cross-differences at some integer shift k. -/
def ErdosMinimumOverlapAsymptoticFloor (C : ℝ) : Prop :=
  0 < C ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ A : Finset (Fin (2 * n)), A.card = n →
        ∃ k : ℤ,
          (C - ε) * (n : ℝ) ≤
            ((A.product (Finset.univ \ A)).filter
              (fun p : Fin (2 * n) × Fin (2 * n) => (p.1.val : ℤ) - (p.2.val : ℤ) = k)).card

private theorem some_difference_large (n : ℕ) (hn : 1 ≤ n) (A : Finset (Fin (2 * n))) (hA : A.card = n) :
    ∃ k : ℤ, n ^ 2 ≤ (4 * n - 1) *
      ((A.product (Finset.univ \ A)).filter
        (fun p : Fin (2 * n) × Fin (2 * n) => (p.1.val : ℤ) - (p.2.val : ℤ) = k)).card := by
  let P := A.product (Finset.univ \ A)
  let D (p : Fin (2 * n) × Fin (2 * n)) : ℤ := (p.1.val : ℤ) - (p.2.val : ℤ)
  let I := Finset.Icc (1 - 2 * (n : ℤ)) (2 * (n : ℤ) - 1)
  let count (k : ℤ) := (P.filter (fun p => D p = k)).card
  have hmap : ∀ p ∈ P, D p ∈ I := by
    intro p _
    apply Finset.mem_Icc.mpr
    have h₁ := p.1.isLt
    have h₂ := p.2.isLt
    change 1 - 2 * (n : ℤ) ≤ (p.1.val : ℤ) - (p.2.val : ℤ) ∧
      (p.1.val : ℤ) - (p.2.val : ℤ) ≤ 2 * (n : ℤ) - 1
    omega
  have hnonempty : I.Nonempty := ⟨0, Finset.mem_Icc.mpr (by omega)⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image I count hnonempty
  have hbound := Finset.card_le_mul_card_image_of_maps_to hmap (count k) hmax
  have hP : P.card = n ^ 2 := by
    calc
      _ = A.card * (Finset.univ \ A).card := Finset.card_product _ _
      _ = _ := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
          Fintype.card_fin, hA, show 2 * n - n = n by omega, pow_two]
  have hI : I.card = 4 * n - 1 := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  rw [hP, hI, Nat.mul_comm] at hbound
  exact ⟨k, hbound⟩

theorem target_bound : ErdosMinimumOverlapAsymptoticFloor (1/4) := by
  refine ⟨by norm_num, ?_⟩
  intro ε hε
  refine ⟨1, ?_⟩
  intro n hn A hA
  obtain ⟨k, hk⟩ := some_difference_large n hn A hA
  refine ⟨k, ?_⟩
  let M := ((A.product (Finset.univ \ A)).filter
    (fun p : Fin (2 * n) × Fin (2 * n) => (p.1.val : ℤ) - (p.2.val : ℤ) = k)).card
  have h : n * n ≤ 4 * n * M := by
    rw [← pow_two]
    exact hk.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hn' : 0 < n := hn
  have hle : n ≤ 4 * M := by
    apply Nat.le_of_mul_le_mul_left _ hn'
    simpa only [Nat.mul_comm 4 n, Nat.mul_assoc] using h
  have hR : (n : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast hle
  have hεn : 0 ≤ ε * (n : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _)
  change ((1 / 4 : ℝ) - ε) * (n : ℝ) ≤ (M : ℝ)
  nlinarith only [hR, hεn]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
