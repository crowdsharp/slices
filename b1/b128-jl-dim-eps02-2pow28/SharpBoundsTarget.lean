module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/jl/b128-jl-dim-eps02-2pow28/ (exclude .lake/) -/


namespace SharpBounds

/-- Johnson–Lindenstrauss Dimension (ε = 1/5, n = 2^{28}): 200 ln(2^{28}) ≤ C (≈ 3881.6) (JL random-projection target dimension for 2^28 points at 20% distortion). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (200 : ℝ) * Real.log ((2 ^ 28 : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (38817 / 10) := by
  unfold target_pred
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  linarith only [Real.log_two_lt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
