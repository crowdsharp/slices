import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.NormNum.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b33-proth-2adic-dominance-threshold/ (exclude .lake/) -/


namespace SharpBounds

/-- Proth–Pocklington 2-Adic Dominance Ratio k / 2^n < C Guaranteeing Primality of k·2^n + 1 (`For odd k >= 1 with k < C * 2^n, any a with a^((k*2^n)/2) == -1 (mod k*2^n + 1) certifies k*2^n + 1 prime`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (k n a : ℕ), 1 ≤ k → k % 2 = 1 → 1 ≤ n → (k : ℝ) < C * (2 : ℝ) ^ n → ((a : ZMod (k * 2 ^ n + 1)) ^ (k * 2 ^ (n - 1)) = -1) → Nat.Prime (k * 2 ^ n + 1)

private theorem proth_criterion (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (hkn : k < 2 ^ n)
    (a : ZMod (k * 2 ^ n + 1)) (ha : a ^ (k * 2 ^ (n - 1)) = -1) :
    Nat.Prime (k * 2 ^ n + 1) := by
  let N := k * 2 ^ n + 1
  change Nat.Prime N
  have hpow : (2 : ℕ)^n = 2^(n-1)*2 := by
    conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ]
  have hN : 1 < N := by
    have hm : 0 < k * 2^n := Nat.mul_pos hk (by positivity)
    dsimp [N]
    omega
  by_contra hcomp
  let p := N.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp2 : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomp
  have hpne : p ≠ 2 := by
    intro he
    have hd : 2 ∣ N := he ▸ hpN
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have hodd : N % 2 = 1 := by
      dsimp [N]
      rw [hpow]
      rw [← Nat.mul_assoc, Nat.add_mod, Nat.mul_mod_left]
    omega
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let f : ZMod N →+* ZMod p := ZMod.castHom hpN _
  let b := f a ^ k
  have hb : b ^ (2^(n-1)) = -1 := by
    dsimp [b]
    rw [← pow_mul, ← map_pow, ha, map_neg, map_one]
  have hb1 : b ^ (2^n) = 1 := by
    rw [hpow,pow_mul,hb]
    simp only [neg_one_sq]
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hb1)
  have hjn : j = n := by
    by_contra hne
    have hjle : j ≤ n-1 := by omega
    have hd : orderOf b ∣ 2 ^ (n-1) :=
      (Nat.dvd_prime_pow Nat.prime_two).mpr ⟨j,hjle,he⟩
    have hc := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hb] at hc
    rcases ZMod.neg_one_eq_one_iff.mp hc with h | h
    · have := hp.two_le
      omega
    · exact hpne h
  have hbne : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow (by positivity)] at hb1
    exact zero_ne_one hb1
  have hd : (2^n : ℕ) ∣ p-1 := by
    rw [← hjn, ← he]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hbne)
  have hpl : 2^n ≤ p-1 := Nat.le_of_dvd (by have := hp.two_le; omega) hd
  have hmul := Nat.mul_le_mul (show k+1 ≤ p by omega) (show 2^n+1 ≤ p by omega)
  dsimp [N] at hp2
  rw [pow_two] at hp2
  have hkpos : 0 < k := hk
  nlinarith

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro k n a hk _ hn hkn ha
  simp only [one_mul] at hkn
  have hkn' : k < 2^n := by exact_mod_cast hkn
  exact proth_criterion k n hk hn hkn' a ha

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
