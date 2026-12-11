import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24MersennePrimeExponentPrimeBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24MersennePrimeExponentPrimeBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under me/b24-mersenne-prime-exponent-prime/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: if `2^n - 1` is prime, then `n` is prime, and every prime
    divisor `p` of `2^q - 1` (for odd prime `q`) satisfies `2 * q ∣ (p - 1)`. -/
def B24MersennePrimeExponentPrimeBound (C : ℝ) : Prop :=
  C = 1 ∧
  (∀ n : ℕ, (2 ^ n - 1).Prime → n.Prime) ∧
  (∀ q p : ℕ, q.Prime → Odd q → p.Prime → p ∣ (2 ^ q - 1) → (2 * q) ∣ (p - 1))

private theorem pow_two_eq_one {p q : ℕ} (h : q ∣ (2 ^ p - 1)) :
    (2 : ZMod q) ^ p = 1 := by
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).2 h
  rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    sub_eq_zero] at hz
  exact hz

private theorem q_ne_two {p q : ℕ} (hp : p ≠ 0) (h : q ∣ (2 ^ p - 1)) : q ≠ 2 := by
  rintro rfl
  have ht : Odd (mersenne p) := mersenne_odd.mpr hp
  exact ht.not_two_dvd_nat h

private theorem two_mul_dvd {p q : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hq : q.Prime) (hd : q ∣ (2 ^ p - 1)) : (2 * p) ∣ (q - 1) := by
  letI : Fact q.Prime := ⟨hq⟩
  have hq2 := q_ne_two hp.ne_zero hd
  have ht : (2 : ZMod q) ≠ 0 := by
    rw [← Nat.cast_ofNat, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => hq2 (((Nat.dvd_prime Nat.prime_two).1 h).resolve_left hq.ne_one)
  have horder : orderOf (2 : ZMod q) = p := by
    refine ((Nat.dvd_prime hp).1 (orderOf_dvd_of_pow_eq_one (pow_two_eq_one hd))).resolve_left ?_
    intro h
    have he : (2 : ZMod q) = 1 := orderOf_eq_one_iff.1 h
    have he' := congrArg (fun x : ZMod q => x - 1) he
    have htwo : (2 : ZMod q) = 1 + 1 := by norm_num
    rw [htwo, add_sub_cancel_right, sub_self] at he'
    exact one_ne_zero he'
  have hpd : p ∣ q - 1 := by
    rw [← horder]
    exact ZMod.orderOf_dvd_card_sub_one ht
  have h2d : 2 ∣ q - 1 := by
    have ho := hq.odd_of_ne_two hq2
    obtain ⟨k,hk⟩ := ho
    exact ⟨k, by omega⟩
  exact hpodd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2d hpd

theorem target_bound : B24MersennePrimeExponentPrimeBound (1) := by
  exact ⟨rfl, fun _ h => h.of_mersenne, fun _ _ => two_mul_dvd⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
