import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Wilson

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24FactorialPrimorialWilsonDivBound (N₀ : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24FactorialPrimorialWilsonDivBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fa/b24-factorial-primorial-wilson-div/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all `n ≥ N₀` (`N₀ = 4`), if `n + 1` is prime then
    `n! + 1` is composite (by Wilson's theorem `(n + 1) ∣ n! + 1`). -/
def B24FactorialPrimorialWilsonDivBound (N₀ : ℝ) : Prop :=
  ∀ n : ℕ, N₀ ≤ (n : ℝ) → (n + 1).Prime → ¬ (Nat.factorial n + 1).Prime

theorem target_bound : B24FactorialPrimorialWilsonDivBound (4) := by
  intro n hn hp hx
  have h4 : 4 ≤ n := by exact_mod_cast hn
  letI : Fact (n + 1).Prime := ⟨hp⟩
  have hw := ZMod.wilsons_lemma (n + 1)
  rw [Nat.add_sub_cancel] at hw
  have hz : ((n.factorial + 1 : ℕ) : ZMod (n + 1)) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, hw, neg_add_cancel]
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have he := (Nat.prime_dvd_prime_iff_eq hp hx).mp hd
  have hlt := Nat.lt_factorial_self (show 3 ≤ n by omega)
  omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
