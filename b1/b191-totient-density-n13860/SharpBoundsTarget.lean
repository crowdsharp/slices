module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/to/b191-totient-density-n13860/ (exclude .lake/) -/


namespace SharpBounds

/-- Euler Totient Density φ(13860)/13860 (n = 13860). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (Nat.totient 13860 : ℝ) / (13860 : ℝ) ≤ C

theorem target_bound : target_pred (16 / 77) := by
  unfold target_pred
  have hphi : Nat.totient 13860 = 2880 := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    norm_num [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat, List.toFinset_cons,
      List.toFinset_nil, Finset.prod_insert, Finset.mem_insert, Finset.notMem_empty]
  rw [hphi]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
