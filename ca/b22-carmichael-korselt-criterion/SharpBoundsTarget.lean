/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22CarmichaelKorseltCriterionBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22CarmichaelKorseltCriterionBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/b22-carmichael-korselt-criterion/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.CarmichaelNumber
import Mathlib.FieldTheory.Finite.Basic

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Korselt's criterion (1899) — composite `n ≥ 2` satisfies
    `a^n ≡ a (mod n)` for all `a` iff `n` is squarefree and `∀ p prime, p ∣ n → (p - 1) ∣ (n - 1)`. -/
def B22CarmichaelKorseltCriterionBound (C : ℝ) : Prop :=
  C = 1 ∧ ∀ n : ℕ, 2 ≤ n → ¬ n.Prime →
    ((∀ a : ZMod n, a ^ n = a) ↔
      (Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1)))

theorem target_bound : B22CarmichaelKorseltCriterionBound 1 := by
  refine ⟨rfl, ?_⟩
  intro n hn hnp
  let : NeZero n := ⟨by omega⟩
  have hn' : n - 1 + 1 = n := by omega
  constructor
  · intro h
    have hgt : 2 < n := by
      have hne : n ≠ 2 := fun he => hnp (he ▸ Nat.prime_two)
      omega
    have hC : Nat.IsCarmichael n := by
      refine ⟨hgt, hnp, ?_⟩
      intro b hb
      have hb0 : b ≠ 0 := by
        rintro rfl
        simp at hb
        omega
      apply (Nat.probablePrime_iff_zmod_one n hb0).2
      have hu : IsUnit (b : ZMod n) :=
        ⟨ZMod.unitOfCoprime b hb, ZMod.coe_unitOfCoprime b hb⟩
      apply hu.mul_left_cancel
      rw [← pow_succ', hn', mul_one]
      exact h _
    exact ⟨hC.squarefree, fun p hp hd => hC.prime_sub_one_dvd hp hd⟩
  · rintro ⟨hs, hdiv⟩ a
    let b := a.val
    have hle : b ≤ b ^ n := by
      by_cases hb : b = 0
      · simp [hb]
      · calc
          b = b ^ 1 := (pow_one b).symm
          _ ≤ b ^ n := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hb) (by omega)
    have hN : n ∣ b ^ n - b := by
      by_cases hzero : b ^ n - b = 0
      · simp [hzero]
      suffices hp : (∏ p ∈ n.primeFactors, p) ∣ b ^ n - b by
        simpa only [Nat.prod_primeFactors_of_squarefree hs] using hp
      rw [Nat.prod_primeFactors_dvd_iff hzero]
      intro p hmem
      obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hmem
      haveI : Fact p.Prime := ⟨hp⟩
      have hP : (b : ZMod p) ^ n = (b : ZMod p) := by
        by_cases hzero' : (b : ZMod p) = 0
        · rw [hzero', zero_pow (by omega)]
        · calc
            _ = ((b : ZMod p) ^ (n - 1)) * (b : ZMod p) := by rw [← pow_succ, hn']
            _ = (b : ZMod p) := by
              obtain ⟨k, hk⟩ := hdiv p hp hpn
              rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one hzero', one_pow, one_mul]
      have hmod : b ≡ b ^ n [MOD p] := by
        apply (ZMod.natCast_eq_natCast_iff b (b ^ n) p).mp
        simpa using hP.symm
      exact Nat.mem_primeFactors.mpr ⟨hp, (Nat.modEq_iff_dvd' hle).mp hmod, hzero⟩
    have hm := (Nat.modEq_iff_dvd' hle).2 hN
    have hz := (ZMod.natCast_eq_natCast_iff b (b ^ n) n).2 hm
    simpa [b, ZMod.natCast_zmod_val] using hz.symm
end SharpBounds

#print axioms SharpBounds.target_bound
