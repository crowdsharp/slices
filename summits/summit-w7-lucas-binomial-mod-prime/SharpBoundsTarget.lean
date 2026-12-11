/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w7-lucas-binomial-mod-prime`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w7-lucas-binomial-mod-prime/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Lucas

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Lucas's Binomial Theorem (C(m, n) ≡ C(m / p, n / p) · C(m % p, n % p) mod p) (`summit-w7-lucas-binomial-mod-prime`):
    Édouard Lucas (1878): for every prime p and all m, n ∈ ℕ, comparing coefficients of X^n in (1 + X)^m = (1 + X^p)^{m/p} (1 + X)^{m%p} over 𝔽_p yields C(m, n) ≡ C(m/p, n/p) C(m%p, n%p) (mod p). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w7-lucas-binomial-mod-prime/`. -/
def target_conjecture : Prop :=
  ∀ (p m n : ℕ), Nat.Prime p →
    Nat.choose m n ≡ Nat.choose (m / p) (n / p) * Nat.choose (m % p) (n % p) [MOD p]



theorem target_theorem : target_conjecture  := by
  intro p m n hp
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  rw [mul_comm]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
