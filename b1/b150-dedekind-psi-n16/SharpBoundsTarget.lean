module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/de/b150-dedekind-psi-n16/ (exclude .lake/) -/


namespace SharpBounds

/-- Dedekind Psi Index ψ(16) = [SL₂(ℤ) : Γ₀(16)] (n = 16). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((16 * ∏ p ∈ (16 : ℕ).primeFactors, (p + 1)) / (∏ p ∈ (16 : ℕ).primeFactors, p) : ℕ) : ℝ)

theorem target_bound : target_pred (24) := by
  unfold target_pred
  norm_num [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat, List.toFinset_cons,
    List.toFinset_nil, Finset.prod_insert, Finset.mem_insert, Finset.notMem_empty]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
