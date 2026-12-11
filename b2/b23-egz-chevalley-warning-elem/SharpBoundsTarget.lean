module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23EgzChevalleyWarningElemBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23EgzChevalleyWarningElemBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eg/b23-egz-chevalley-warning-elem/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Chevalley–Warning theorem over `ZMod p` for a single polynomial
    `f` of total degree `< n`: `p ∣ #{x : Fin n → ZMod p | MvPolynomial.eval x f = 0}` (`C = 1`). -/
def B23EgzChevalleyWarningElemBound (C : ℝ) : Prop :=
  C = 1 ∧ ∀ (p n : ℕ) [Fact p.Prime] (f : MvPolynomial (Fin n) (ZMod p)),
    f.totalDegree < n →
    p ∣ (Finset.univ.filter (fun x : Fin n → ZMod p => MvPolynomial.eval x f = 0)).card

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : B23EgzChevalleyWarningElemBound (1) := by
  unfold B23EgzChevalleyWarningElemBound
  refine ⟨rfl,?_⟩
  intro p n _ f hf
  have h := char_dvd_card_solutions p (f := f) (by simpa only [Fintype.card_fin] using hf)
  rw [Fintype.card_subtype] at h
  exact h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
