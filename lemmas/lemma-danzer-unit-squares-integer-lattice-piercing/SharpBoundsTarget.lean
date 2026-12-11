/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_danzer_unit_squares_integer_lattice_piercing/ -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Integer Lattice Piercing of Arbitrary Translated Axis-Aligned Squares of Side ≥ 1 (`lemma-danzer-unit-squares-integer-lattice-piercing`): Every closed axis-aligned square [x₀, x₀ + s] × [y₀, y₀ + s] of side length s ≥ 1 contains the integer lattice point (⌈x₀⌉, ⌈y₀⌉) ∈ ℤ². -/
def lemma_danzer_unit_squares_integer_lattice_piercing_spec : Prop :=
  ∀ (x₀ y₀ s : ℝ), 1 ≤ s →
    ∃ m n : ℤ,
      x₀ ≤ (m : ℝ) ∧ (m : ℝ) ≤ x₀ + s ∧
      y₀ ≤ (n : ℝ) ∧ (n : ℝ) ≤ y₀ + s

private theorem pierce (x y s : ℝ) (hs : 1≤s) :
    ∃ m n : ℤ, x≤(m:ℝ) ∧ (m:ℝ)≤x+s ∧ y≤(n:ℝ) ∧ (n:ℝ)≤y+s := by
  refine ⟨⌈x⌉,⌈y⌉,Int.le_ceil _,?_,Int.le_ceil _,?_⟩
  · linarith only [Int.ceil_lt_add_one x,hs]
  · linarith only [Int.ceil_lt_add_one y,hs]

theorem target_lemma : lemma_danzer_unit_squares_integer_lattice_piercing_spec := pierce

#print axioms target_lemma

end CrowdSharp.Lemmas
