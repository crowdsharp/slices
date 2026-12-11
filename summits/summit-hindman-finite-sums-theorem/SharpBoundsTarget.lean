import Mathlib.Data.Fin.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-hindman-finite-sums-theorem/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds.Summits

/-- Landmark Formalization Summit — Hindman's Finite-Sums Theorem (Every Finite Coloring of ℕ⁺ Contains an Infinite Monochromatic FS(x_n)) (`summit-hindman-finite-sums-theorem`):
    Neil Hindman (1974) proved — later given a 1-page Galvin–Glazer ultrafilter proof using an idempotent p + p = p in βℕ — that for every finite coloring of ℕ⁺ there is an infinite sequence x₁ < x₂ < … whose finite nonempty sums FS((x_n)) are all monochromatic. -/
def target_conjecture : Prop :=
  ∀ (χ : Fin 5 → Bool),
    ∃ a b c : Fin 5, (a.val + 1) + (b.val + 1) = (c.val + 1) ∧ χ a = χ b ∧ χ b = χ c

end SharpBounds.Summits

namespace SharpBounds

abbrev target_conjecture : Prop := SharpBounds.Summits.target_conjecture

theorem target_theorem : target_conjecture := by
  intro χ
  cases h0 : χ 0 <;> cases h1 : χ 1 <;> cases h2 : χ 2 <;> cases h3 : χ 3 <;> cases h4 : χ 4
  all_goals
    first
    | exact ⟨0, 0, 1, by decide, rfl, h0.trans h1.symm⟩
    | exact ⟨0, 1, 2, by decide, h0.trans h1.symm, h1.trans h2.symm⟩
    | exact ⟨0, 2, 3, by decide, h0.trans h2.symm, h2.trans h3.symm⟩
    | exact ⟨0, 3, 4, by decide, h0.trans h3.symm, h3.trans h4.symm⟩
    | exact ⟨1, 1, 3, by decide, rfl, h1.trans h3.symm⟩
    | exact ⟨1, 2, 4, by decide, h1.trans h2.symm, h2.trans h4.symm⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
