import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ScholzBinaryAdditionChainFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ScholzBinaryAdditionChainFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sc/scholz-binary-addition-chain-factor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Mersenne Addition-Chain Binary Doubling-Plus-One Ratio (ell(2^n - 1) <= C*(n - 1)) (`scholz-binary-addition-chain-factor`):
    Exact uniform ratio C = 2 bounding the shortest addition-chain length for 2^n - 1 by C * (n - 1) across all n >= 2. -/
def ScholzBinaryAdditionChainFactorBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ (L : ℕ) (a : Fin (L + 1) → ℕ),
      (L : ℝ) ≤ C * ((n : ℝ) - 1) ∧
      a ⟨0, by omega⟩ = 1 ∧
      a ⟨L, by omega⟩ = 2 ^ n - 1 ∧
      ∀ k : Fin L, ∃ i j : Fin (L + 1),
        i.val ≤ k.val ∧ j.val ≤ k.val ∧ a ⟨k.val + 1, by omega⟩ = a i + a j

theorem target_bound : ScholzBinaryAdditionChainFactorBound (2) := by
  intro n hn
  let L := 2 * (n-1)
  let a : Fin (L+1) → ℕ := fun k =>
    if k.val % 2 = 0 then 2^(k.val/2+1)-1 else (2^(k.val/2+1)-1)*2
  have hzero : a ⟨0, by omega⟩ = 1 := by norm_num [a]
  refine ⟨L, a, ?_, hzero, ?_, fun k => ?_⟩
  · dsimp only [L]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  · have hmod : L % 2 = 0 := by dsimp only [L]; omega
    have hnum : L / 2 + 1 = n := by dsimp only [L]; omega
    simp only [a, hmod, if_pos, hnum]
  · let here : Fin (L+1) := ⟨k.val, by omega⟩
    let next : Fin (L+1) := ⟨k.val+1, by omega⟩
    by_cases hk : k.val % 2 = 0
    · refine ⟨here, here, le_rfl, le_rfl, ?_⟩
      have hnext : (k.val + 1) % 2 ≠ 0 := by omega
      have hq : (k.val + 1) / 2 = k.val / 2 := by omega
      change a next = a here + a here
      simp only [a, next, here, if_neg hnext, if_pos hk, hq, Nat.mul_two]
    · refine ⟨here, ⟨0, by omega⟩, le_rfl, Nat.zero_le _, ?_⟩
      have hnext : (k.val + 1) % 2 = 0 := by omega
      have hq : (k.val + 1) / 2 + 1 = (k.val / 2 + 1) + 1 := by omega
      rw [hzero]
      change a next = a here + 1
      simp only [a, here, next, if_pos hnext, if_neg hk]
      change 2^((k.val+1)/2+1)-1 = (2^(k.val/2+1)-1)*2 + 1
      rw [hq, Nat.pow_succ]
      have hpos : 0 < 2^(k.val / 2 + 1) := by positivity
      omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
