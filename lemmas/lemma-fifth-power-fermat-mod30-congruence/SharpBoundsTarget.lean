import Mathlib.Data.ZMod.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_fifth_power_fermat_mod30_congruence/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Fifth-Power Mod-30 Identity (n⁵ ≡ n mod 30 for Every Integer n, Forcing a + b ≡ c + d mod 30 whenever a⁵ + b⁵ = c⁵ + d⁵!) (`lemma-fifth-power-fermat-mod30-congruence`): Because n⁵ − n = n(n − 1)(n + 1)(n² + 1) is divisible by 2, 3, and 5 for every integer n, 30 ∣ (n⁵ − n) universally — forcing every hypothetical solution of a⁵ + b⁵ = c⁵ + d⁵ to satisfy a + b ≡ c + d (mod 30)! -/
def lemma_fifth_power_fermat_mod30_congruence_spec : Prop :=
  ∀ n : ℤ, (30 : ℤ) ∣ (n ^ 5 - n)

theorem target_lemma : lemma_fifth_power_fermat_mod30_congruence_spec := by
  intro n
  have h : ∀ x : ZMod 30, x ^ 5 = x := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 30).mp
  rw [Int.cast_sub, Int.cast_pow, h, sub_self]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
