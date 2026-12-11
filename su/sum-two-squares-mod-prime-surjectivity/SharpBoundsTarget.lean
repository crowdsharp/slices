import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.SumTwoSquaresModPrimeSurjectivityBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : SumTwoSquaresModPrimeSurjectivityBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/su/sum-two-squares-mod-prime-surjectivity/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Lagrange Finite-Field Two-Squares Pigeonhole Overlap Count (|{x² : x ∈ 𝔽_p}| + |{r − y² : y ∈ 𝔽_p}| − p ≥ C = 1) (`sum-two-squares-mod-prime-surjectivity`):
    Exact sharp pigeonhole overlap excess C = 1 proving x^2 + y^2 = r is solvable in ZMod p for all odd primes p. -/
def SumTwoSquaresModPrimeSurjectivityBound (C : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (r : ZMod p),
    3 ≤ p →
    let sq := Finset.univ.image (fun x : ZMod p => x ^ 2)
    let rsq := Finset.univ.image (fun y : ZMod p => r - y ^ 2)
    C ≤ ((sq.card + rsq.card : ℕ) : ℝ) - (p : ℝ)

theorem target_bound : SumTwoSquaresModPrimeSurjectivityBound (1) := by
  intro p hp r hp3
  classical
  dsimp only
  let sq := Finset.univ.image (fun x : ZMod p => x ^ 2)
  let rsq := Finset.univ.image (fun y : ZMod p => r - y ^ 2)
  have hsq0 : (Finset.univ : Finset (ZMod p)).card ≤ 2 * sq.card := by
    apply Finset.card_le_mul_card_image
    intro v hv
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hv
    refine (Finset.card_le_card (t := {w, -w}) ?_).trans Finset.card_le_two
    intro x hx
    have he := (Finset.mem_filter.mp hx).2
    exact Finset.mem_insert.mpr ((sq_eq_sq_iff_eq_or_eq_neg.mp he).imp id Finset.mem_singleton.mpr)
  have hsq : p ≤ 2 * sq.card := by simpa only [Finset.card_univ, ZMod.card] using hsq0
  have hsame : rsq.card = sq.card := by
    have hi : Function.Injective (fun v : ZMod p => r-v) := fun a b h => by
      have he : r - (r - a) = r - (r - b) := congrArg (fun x => r-x) h
      simpa only [sub_sub_cancel] using he
    have h : rsq = sq.image (fun v => r-v) := by dsimp only [sq,rsq]; rw [Finset.image_image]; rfl
    rw [h, Finset.card_image_of_injective _ hi]
  have hodd := hp.out.odd_of_ne_two (by omega)
  obtain ⟨z,hz⟩ := hodd
  have hc : 1 + p ≤ sq.card + rsq.card := by omega
  change (1 : ℝ) ≤ ((sq.card + rsq.card : ℕ) : ℝ) - p
  rw [le_sub_iff_add_le]
  exact_mod_cast hc

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
