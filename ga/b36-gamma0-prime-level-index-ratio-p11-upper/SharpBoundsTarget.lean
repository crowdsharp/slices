module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b36-gamma0-prime-level-index-ratio-p11-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Hecke Congruence Subgroup Index Ratio [SL₂(ℤ) : Γ₀(p)] / p ≤ C for Primes p ≥ 11 (`sup_{p >= 11 prime} (p + 1) / p <= C  (12/11 = 1.090909...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → 11 ≤ p → ((p : ℝ) + 1) ≤ C * (p : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (12 / 11) := by
  unfold target_pred
  intro p _ hp
  have hp' : (11:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  linarith only [hp']

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
