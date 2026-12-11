module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23SternPolignac2kCounterexampleBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23SternPolignac2kCounterexampleBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b23-stern-polignac-2k-counterexample/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: there exists an odd `n > 1` with `n ≤ C` that cannot be written
    as `p + 2^k` for any prime `p` and `k : ℕ` (exact smallest: `C = 127`). -/
def B23SternPolignac2kCounterexampleBound (C : ℝ) : Prop :=
  ∃ n : ℕ, Odd n ∧ 1 < n ∧ (n : ℝ) ≤ C ∧
    ∀ p k : ℕ, p.Prime → p + 2 ^ k ≠ n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : B23SternPolignac2kCounterexampleBound (127) := by
  unfold B23SternPolignac2kCounterexampleBound
  refine ⟨127, ⟨63, by norm_num⟩, by norm_num, by norm_num, ?_⟩
  intro p k hp h
  have hk : k < 7 := by
    by_contra! hk
    have hbig : (2:ℕ)^7 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk
    norm_num at hbig
    omega
  interval_cases k
  · have e : p = 126 := by norm_num at h; omega
    subst p
    norm_num at hp
  · have e : p = 125 := by norm_num at h; omega
    subst p
    norm_num at hp
  · have e : p = 123 := by norm_num at h; omega
    subst p
    norm_num at hp
  · have e : p = 119 := by norm_num at h; omega
    subst p
    norm_num at hp
  · have e : p = 111 := by norm_num at h; omega
    subst p
    norm_num at hp
  · have e : p = 95 := by norm_num at h; omega
    subst p
    norm_num at hp
  · have e : p = 63 := by norm_num at h; omega
    subst p
    norm_num at hp

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
