module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ad/b40-admissible-k6-minimal-diameter-16/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimal Diameter H(6) = h₆ − h₁ ≤ C of an Admissible Prime 6-Tuple (`min{h6 : 0 = h1 < h2 < h3 < h4 < h5 < h6, forall p in {2,3,5}, |{h_i mod p}| < p} <= C  (20 -> sharp 16)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset ℕ, S.card = 6 ∧ 0 ∈ S ∧ (∀ p ∈ ({2, 3, 5} : Finset ℕ), (S.image (fun h => h % p)).card < p) ∧ (∀ h ∈ S, (h : ℝ) ≤ C)

theorem target_bound : target_pred (16) := by
  unfold target_pred
  let H : Finset ℕ := {0, 4, 6, 10, 12, 16}
  have hc : H.card = 6 := by decide
  refine ⟨H,hc,by decide,?_,?_⟩
  ·
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  ·
    intro h hh
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
