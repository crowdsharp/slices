/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-proth-primality-theorem/ -/

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Proth's theorem: if N = k·2^n + 1 with 0 < k < 2^n and a^{(N-1)/2} ≡ -1 (mod N), then N is prime. -/
def bridge_proth_theorem_spec : Prop :=
  ∀ (k n : ℕ) (a : ZMod (k * 2 ^ n + 1)),
    1 ≤ k → k < 2 ^ n → 1 ≤ n →
    a ^ (k * 2 ^ (n - 1)) = -1 →
    Nat.Prime (k * 2 ^ n + 1)

private theorem full_two_power {t k n : ℕ} (ht : t ≠ 0) (hk : k ≠ 0) (hn : 1 ≤ n)
    (hlarge : t ∣ k * 2 ^ n) (hsmall : ¬t ∣ k * 2 ^ (n - 1)) : 2 ^ n ∣ t := by
  have hp : Nat.Prime 2 := Nat.prime_two
  by_contra! h
  have hval : t.factorization 2 < n :=
    lt_of_not_ge (fun hc => h ((hp.pow_dvd_iff_le_factorization ht).2 hc))
  apply hsmall
  apply (Nat.factorization_le_iff_dvd ht (Nat.mul_ne_zero hk (by positivity))).mp
  have hbig := (Nat.factorization_le_iff_dvd ht (Nat.mul_ne_zero hk (by positivity))).mpr hlarge
  intro r
  have hbig' := hbig r
  rw [Nat.factorization_mul hk (by positivity)] at hbig' ⊢
  simp only [Finsupp.add_apply, Nat.factorization_pow, hp.factorization, Finsupp.smul_apply] at hbig' ⊢
  by_cases hr : r = 2
  · subst r
    simp only [Finsupp.single_eq_same, smul_eq_mul, mul_one]
    omega
  · simp only [Finsupp.single_eq_of_ne hr, smul_eq_mul, mul_zero, add_zero] at hbig' ⊢
    exact hbig'

theorem target_lemma : bridge_proth_theorem_spec := by
  intro k n a hk hklt hn ha
  let N := k * 2 ^ n + 1
  let p := N.minFac
  let E := k * 2 ^ (n - 1)
  have htwo : 0 < (2 : ℕ)^n := by positivity
  have hE : 0 < E := by
    dsimp [E]
    exact Nat.mul_pos (by omega) (by positivity)
  have hdbl : E * 2 = k * 2 ^ n := by
    have hn' : n - 1 + 1 = n := by omega
    conv_rhs => rw [← hn', pow_succ]
    simp only [E, Nat.mul_assoc]
  have hN : 1 < N := by
    dsimp [N]
    have hkp : 0 < k * 2 ^ n := Nat.mul_pos (by omega) htwo
    omega
  have hp : Nat.Prime p := Nat.minFac_prime (by omega : N ≠ 1)
  have hpd : p ∣ N := Nat.minFac_dvd N
  have hp₂ : p ≠ 2 := by
    intro h
    have he : 2 ∣ N := h ▸ hpd
    obtain ⟨q, hq⟩ := he
    have hN' : N = E * 2 + 1 := by simp only [N, hdbl]
    omega
  have hpp : 2 < p := lt_of_le_of_ne hp.two_le hp₂.symm
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let a' := ZMod.castHom hpd (ZMod p) a
  have ha' : a' ^ E = -1 := by
    have h := congrArg (ZMod.castHom hpd (ZMod p)) ha
    simpa only [a', E, map_pow, map_neg, map_one] using h
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := calc
      (2 : ZMod p) = (1 : ZMod p) + 1 := by rw [one_add_one_eq_two]
      _ = (-1 : ZMod p) + 1 := congrArg (fun z : ZMod p => z + 1) h.symm
      _ = 0 := by simp
    have hpD : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h2
    exact (not_lt_of_ge (Nat.le_of_dvd (by decide) hpD)) hpp
  have ha0 : a' ≠ 0 := by
    intro hx
    rw [hx, zero_pow hE.ne'] at ha'
    exact (neg_ne_zero.mpr one_ne_zero) ha'.symm
  let t := orderOf a'
  have hh : a' ^ (k * 2 ^ n) = 1 := by
    rw [← hdbl, pow_mul, ha']
    simp
  have ht : t ≠ 0 := (orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨k * 2 ^ n, Nat.mul_pos (by omega) htwo, hh⟩)).ne'
  have hsmall : ¬t ∣ E := by
    intro h
    exact hneg (ha'.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hpow := full_two_power ht (by omega : k ≠ 0) hn (orderOf_dvd_of_pow_eq_one hh) hsmall
  have htd : t ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  have hu : 2 ^ n ≤ p - 1 := Nat.le_of_dvd (by omega : 0 < p - 1) (hpow.trans htd)
  by_contra hnp
  have hsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega : 0 < N) hnp
  have hmul := Nat.mul_lt_mul_of_pos_right hklt htwo
  have hlt : (2 ^ n : ℕ) ^ 2 < p ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
  rw [pow_two] at hlt
  dsimp [N] at hsq
  omega

#print axioms target_lemma

end CrowdSharp.Lemmas
