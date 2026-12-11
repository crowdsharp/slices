import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.AjtDimension2MinPrimeFieldBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : AjtDimension2MinPrimeFieldBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/aj/ajt-dimension-2-min-prime-field/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Dimension n = 2 Alon–Jaeger–Tarsi Minimum Prime Field Size Threshold (∀ Primes p ≥ C = 5, GL₂(𝔽_p) Admits Nowhere-Zero Input/Output!) (`ajt-dimension-2-min-prime-field`):
    Exact minimum prime threshold C = 5 guaranteeing nowhere-zero input/output vectors for all GL_2(F_p) matrices. -/
def AjtDimension2MinPrimeFieldBound (C : ℝ) : Prop :=
  5 ≤ C ∧
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (M : Matrix (Fin 2) (Fin 2) (ZMod p)),
    C ≤ (p : ℝ) → IsUnit (Matrix.det M) →
    ∃ x : Fin 2 → ZMod p,
      x 0 ≠ 0 ∧ x 1 ≠ 0 ∧
      (M 0 0 * x 0 + M 0 1 * x 1 ≠ 0) ∧
      (M 1 0 * x 0 + M 1 1 * x 1 ≠ 0)

theorem target_bound : AjtDimension2MinPrimeFieldBound (5) := by
  classical
  refine ⟨le_rfl, ?_⟩
  intro p pp M hp hdet
  have hp' : 5 ≤ p := by exact_mod_cast hp
  haveI : NeZero p := ⟨pp.out.ne_zero⟩
  have hdet' := hdet.ne_zero
  rw [Matrix.det_fin_two] at hdet'
  have hrow (i : Fin 2) : M i 1 = 0 → M i 0 ≠ 0 := by
    intro h₁ h₀
    fin_cases i
    · change M 0 0 = 0 at h₀
      change M 0 1 = 0 at h₁
      simp only [h₀, h₁, zero_mul, mul_zero, sub_self, ne_self_iff_false] at hdet'
    · change M 1 0 = 0 at h₀
      change M 1 1 = 0 at h₁
      simp only [h₀, h₁, zero_mul, mul_zero, sub_self, ne_self_iff_false] at hdet'
  let roots (i : Fin 2) := Finset.univ.filter (fun t : ZMod p => M i 0 + M i 1 * t = 0)
  have hroots (i : Fin 2) : (roots i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha₀ := (Finset.mem_filter.mp ha).2
    have hb₀ := (Finset.mem_filter.mp hb).2
    by_cases hi : M i 1 = 0
    · exact (hrow i hi (by simpa only [hi, zero_mul, add_zero] using ha₀)).elim
    · exact mul_left_cancel₀ hi (add_left_cancel (ha₀.trans hb₀.symm))
  let B := ({0} : Finset (ZMod p)) ∪ roots 0 ∪ roots 1
  have hB : B.card ≤ 3 := by
    have h₁ := Finset.card_union_le (({0} : Finset (ZMod p)) ∪ roots 0) (roots 1)
    have h₂ := Finset.card_union_le ({0} : Finset (ZMod p)) (roots 0)
    have hr₀ := hroots 0
    have hr₁ := hroots 1
    rw [Finset.card_singleton] at h₂
    change ((({0} : Finset (ZMod p)) ∪ roots 0) ∪ roots 1).card ≤ 3
    omega
  have hnot : ¬ (Finset.univ : Finset (ZMod p)) ⊆ B := by
    intro hs
    have h := Finset.card_le_card hs
    rw [Finset.card_univ, ZMod.card] at h
    omega
  obtain ⟨t, _, ht⟩ := Finset.not_subset.mp hnot
  have ht₀ : t ≠ 0 := fun h => ht (Finset.mem_union.mpr (Or.inl
    (Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr h)))))
  have ht₁ : M 0 0 + M 0 1 * t ≠ 0 := fun h => ht (Finset.mem_union.mpr (Or.inl
    (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))))
  have ht₂ : M 1 0 + M 1 1 * t ≠ 0 := fun h => ht (Finset.mem_union.mpr
    (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  refine ⟨![1,t], one_ne_zero, ht₀, ?_, ?_⟩
  · change M 0 0 * 1 + M 0 1 * t ≠ 0
    simpa only [mul_one] using ht₁
  · change M 1 0 * 1 + M 1 1 * t ≠ 0
    simpa only [mul_one] using ht₂

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
