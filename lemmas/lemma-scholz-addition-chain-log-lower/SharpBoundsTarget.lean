import Mathlib.Data.Nat.Init
import Mathlib.Algebra.Order.GroupWithZero.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_scholz_addition_chain_log_lower_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_scholz_addition_chain_log_lower_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-scholz-addition-chain-log-lower`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-scholz-addition-chain-log-lower/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Addition-Chain Doubling Ceiling (a_k ≤ 2^k) & Binary Length Lower Bound ℓ(2^n − 1) ≥ n (`lemma-scholz-addition-chain-log-lower`): Proves that every term a_k of any valid addition chain satisfies a_k <= 2^k (with equality iff every step doubles the previous term), immediately yielding ℓ(2^n - 1) >= n for all n >= 2 (since 2^{n-1} < 2^n - 1 for n >= 2). -/
def lemma_scholz_addition_chain_log_lower_spec : Prop :=
  ∀ (L : ℕ) (a : Fin (L + 1) → ℕ),
    a ⟨0, by omega⟩ = 1 →
    (∀ k : Fin L, ∃ i j : Fin (L + 1),
      i.val ≤ k.val ∧ j.val ≤ k.val ∧ a ⟨k.val + 1, by omega⟩ = a i + a j) →
    (∀ k : Fin (L + 1), a k ≤ 2 ^ k.val) ∧
    (∀ n : ℕ, 2 ≤ n → a ⟨L, by omega⟩ = 2 ^ n - 1 → n ≤ L)

theorem target_lemma : lemma_scholz_addition_chain_log_lower_spec := by
  intro L a hzero hstep
  have hall (k : ℕ) (hk : k ≤ L) : a ⟨k, by omega⟩ ≤ 2^k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => simpa only [pow_zero] using hzero.le
      | succ k =>
        obtain ⟨i,j,hi,hj,heq⟩ := hstep ⟨k, by omega⟩
        change i.val ≤ k at hi
        change j.val ≤ k at hj
        have hip := Nat.pow_le_pow_right (by decide : 0 < 2) hi
        have hjp := Nat.pow_le_pow_right (by decide : 0 < 2) hj
        have hib := (ih i.val (by omega) (by omega)).trans hip
        have hjb := (ih j.val (by omega) (by omega)).trans hjp
        change a i ≤ 2^k at hib
        change a j ≤ 2^k at hjb
        rw [heq, Nat.pow_succ]
        omega
  refine ⟨fun k => hall k.val (by omega), fun n hn heq => ?_⟩
  by_contra! hL
  have hsmall := (hall L le_rfl).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show L ≤ n-1 by omega))
  rw [heq] at hsmall
  have hpow : 1 < 2^(n-1) := by
    simpa only [pow_zero] using (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show 0 < n-1 by omega))
  have hexp : n-1+1 = n := by omega
  have hval : 2^n = 2^(n-1)*2 := by
    rw [← Nat.pow_succ]
    change 2^n = 2^(n-1+1)
    rw [hexp]
  rw [hval] at hsmall
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
