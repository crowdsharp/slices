module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23Egz1dExact2nMinus1Bound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23Egz1dExact2nMinus1Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eg/b23-egz-1d-exact-2n-minus-1/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Erdős–Ginzburg–Ziv theorem (1961) — for every `n ≥ 1`, any
    sequence of `2n - 1` integers contains an `n`-element subsequence summing to `0 (mod n)` (`C = 2`). -/
def B23Egz1dExact2nMinus1Bound (C : ℝ) : Prop :=
  C = 2 ∧ ∀ (n : ℕ) (a : Fin (2 * n - 1) → ℤ), 1 ≤ n →
    ∃ S : Finset (Fin (2 * n - 1)), S.card = n ∧ (n : ℤ) ∣ (∑ i ∈ S, a i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : B23Egz1dExact2nMinus1Bound (2) := by
  unfold B23Egz1dExact2nMinus1Bound
  refine ⟨rfl,?_⟩
  intro n a _
  obtain ⟨S,_,hS,h⟩ := Int.erdos_ginzburg_ziv (n := n) (s := Finset.univ) a
    (by simp only [Finset.card_univ, Fintype.card_fin, le_rfl])
  exact ⟨S,hS,h⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
