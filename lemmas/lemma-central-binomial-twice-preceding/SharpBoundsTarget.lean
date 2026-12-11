/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_central_binomial_twice_preceding_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_central_binomial_twice_preceding_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-central-binomial-twice-preceding`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-central-binomial-twice-preceding/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Central Binomial Doubling Identity (C(2n, n) = 2 · C(2n − 1, n − 1) for All n ≥ 1) (`lemma-central-binomial-twice-preceding`): Proves without factorials that C(2n, n) is always even for n ≥ 1 by Pascal's recurrence and C(2n − 1, n) = C(2n − 1, n − 1). -/
def lemma_central_binomial_twice_preceding_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nat.choose (2 * n) n = 2 * Nat.choose (2 * n - 1) (n - 1)

private theorem central_double (n : ℕ) (hn : 1 ≤ n) :
    (2*n).choose n = 2*((2*n-1).choose (n-1)) := by
  cases n with
  | zero => omega
  | succ n =>
    have he : (2*n+1).choose (n+1) = (2*n+1).choose n := by
      simpa only [show 2*n+1-n=n+1 by omega] using Nat.choose_symm (show n ≤ 2*n+1 by omega)
    rw [show 2*(n+1)=(2*n+1)+1 by omega, Nat.choose_succ_succ', he,
      show 2*n+1+1-1=2*n+1 by omega, Nat.succ_sub_one]
    omega

theorem target_lemma : lemma_central_binomial_twice_preceding_spec := by
  exact central_double

end CrowdSharp.Lemmas



#print axioms CrowdSharp.Lemmas.target_lemma
