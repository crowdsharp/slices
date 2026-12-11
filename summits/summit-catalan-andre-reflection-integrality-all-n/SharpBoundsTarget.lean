/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-catalan-andre-reflection-integrality-all-n`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-catalan-andre-reflection-integrality-all-n/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — André Reflection Catalan Integrality Theorem (C_n = C(2n, n) − C(2n, n − 1) = C(2n, n) / (n + 1) ∀ n ≥ 1) (`summit-catalan-andre-reflection-integrality-all-n`):
    Désiré André's 1887 Ballot Reflection Principle expresses the n-th Catalan number as an explicit integer difference C_n = C(2n, n) − C(2n, n − 1), proving immediately that n + 1 divides C(2n, n) for ALL n ∈ ℕ and C_{n+1} / C_n = 2(2n + 1)/(n + 2) < 4!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-catalan-andre-reflection-integrality-all-n/`. -/
def target_conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((n + 1) * (Nat.choose (2 * n) n - Nat.choose (2 * n) (n - 1)) = Nat.choose (2 * n) n) ∧
    ((n + 1) ∣ Nat.choose (2 * n) n)

theorem target_theorem : target_conjecture := by
  intro n hn
  let A := Nat.choose (2*n) n
  let B := Nat.choose (2*n) (n-1)
  have h₁ : n - 1 + 1 = n := by omega
  have h₂ : 2 * n - (n - 1) = n + 1 := by omega
  have h := Nat.choose_succ_right_eq (2*n) (n-1)
  rw [h₁,h₂] at h
  have hab : (n+1)*B = n*A := by simpa only [A,B,Nat.mul_comm] using h.symm
  have hcore : (n+1)*(A-B) = A := by
    rw [Nat.mul_sub_left_distrib, hab, Nat.add_mul, Nat.one_mul]
    omega
  exact ⟨hcore, ⟨A-B, hcore.symm⟩⟩

#print axioms target_theorem

end SharpBounds
