import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.EhrhartUnitSimplex2dConstantTermBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : EhrhartUnitSimplex2dConstantTermBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eh/ehrhart-unit-simplex-2d-constant-term/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 2D Standard Lattice Simplex t·Δ₂ Ehrhart Polynomial Constant Term L_{Δ₂}(0) (|(t Δ₂) ∩ ℤ²| − t²/2 − 3t/2 = C = 1) (`ehrhart-unit-simplex-2d-constant-term`):
    Exact Ehrhart constant term C = 1 of the dilated 2D standard lattice simplex. -/
def EhrhartUnitSimplex2dConstantTermBound (C : ℝ) : Prop :=
  C ≤ 1 ∧
  ∀ t : ℕ,
    let pts := ((Finset.range (t + 1)).product (Finset.range (t + 1))).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ t)
    C ≤ (pts.card : ℝ) - ((1 / 2 : ℝ) * ((t : ℝ) ^ 2)) - ((3 / 2 : ℝ) * (t : ℝ))

theorem target_bound : EhrhartUnitSimplex2dConstantTermBound (1) := by
  refine ⟨le_rfl, ?_⟩
  intro t pts
  let R := Finset.range (t + 1)
  have hmap : ∀ p ∈ pts, p.1 ∈ R := fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hfiber (x : ℕ) (hx : x ∈ R) : (pts.filter fun p => p.1 = x).card = t + 1 - x := by
    have hxl : x < t + 1 := Finset.mem_range.mp hx
    have he : (pts.filter fun p => p.1 = x) = (Finset.range (t + 1 - x)).image (fun y => (x, y)) := by
      apply Finset.ext
      rintro ⟨a, b⟩
      constructor
      · intro hp
        obtain ⟨hpt, heq⟩ := Finset.mem_filter.mp hp
        change a = x at heq
        subst a
        have hab : x + b ≤ t := (Finset.mem_filter.mp hpt).2
        exact Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr (by omega), rfl⟩
      · intro hp
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hp
        have hy' := Finset.mem_range.mp hy
        have hr : (x, y) ∈ R.product R := Finset.mk_mem_product hx (Finset.mem_range.mpr (by omega))
        have hpt : (x, y) ∈ pts.filter (fun p => p.1 = x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr, by change x + y ≤ t; omega⟩, rfl⟩
        exact heq ▸ hpt
    rw [he, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h), Finset.card_range]
  have hsum : pts.card = (∑ x ∈ R, x) + (t + 1) := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    calc
      _ = (∑ x ∈ R, (t + 1 - x)) := Finset.sum_congr rfl hfiber
      (∑ x ∈ R, (t + 1 - x)) = (∑ x ∈ R, ((t + 1 - 1 - x) + 1)) := by
        apply Finset.sum_congr rfl
        intro x hx
        have := Finset.mem_range.mp hx
        omega
      _ = _ := by
        dsimp only [R]
        rw [Finset.sum_range_reflect (fun x : ℕ => x + 1) (t + 1), Finset.sum_add_distrib,
          Finset.sum_const_nat (fun _ _ => rfl), Finset.card_range, Nat.mul_one]
  have hsum₂ : (∑ x ∈ R, x) * 2 = (t + 1) * t := by
    simpa only [R, Nat.add_sub_cancel] using (Finset.sum_range_id_mul_two (t + 1))
  have hn : pts.card * 2 = (t + 1) * t + (t + 1) * 2 := by rw [hsum, Nat.add_mul, hsum₂]
  have hr : (pts.card : ℝ) * 2 = ((t : ℝ) + 1) * (t : ℝ) + ((t : ℝ) + 1) * 2 := by exact_mod_cast hn
  nlinarith only [hr]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
