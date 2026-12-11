import Mathlib.FieldTheory.Finite.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_warren_bray_fermat_square_implies_wieferich/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Warren–Bray (1967) Reduction: Any Prime Square Dividing a Fermat Number Must Be a Wieferich Prime (p² ∣ 2^{2^m} + 1 ⇒ p² ∣ 2^{p−1} − 1!) (`lemma-warren-bray-fermat-square-implies-wieferich`): If p² ∣ 2^{2^m} + 1, squaring modulo p² gives 2^{2^{m+1}} ≡ 1 (mod p²), while modulo p we have 2^{2^m} ≡ −1 ≢ 1 (mod p) (since p is odd), so ord_p(2) = 2^{m+1} divides p − 1 by Fermat's Little Theorem; raising 2^{2^{m+1}} ≡ 1 (mod p²) to the ((p − 1)/2^{m+1})-th power immediately yields 2^{p−1} ≡ 1 (mod p²)!! -/
def lemma_warren_bray_fermat_square_implies_wieferich_spec : Prop :=
  ∀ (m p : ℕ), Nat.Prime p → ((p ^ 2) ∣ (2 ^ (2 ^ m) + 1)) →
    ((p ^ 2) ∣ (2 ^ (p - 1) - 1))

private theorem fermat_square_reduction (m p : ℕ) (hp : Nat.Prime p)
    (h : p^2 ∣ 2^(2^m)+1) :
    (2^(m+1) ∣ p-1) ∧ (p^2 ∣ 2^(p-1)-1) := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsmall : p ∣ 2^(2^m)+1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans h
  have hcast : (2 : ZMod p)^(2^m) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      (ZMod.natCast_eq_zero_iff _ _).mpr hsmall
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_pow (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)), zero_add] at hcast
    exact one_ne_zero hcast
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h2
    rw [h2, zero_pow (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)), zero_add] at hcast
    exact one_ne_zero hcast
  have hP : (2 : ZMod p)^(2^m) = -1 := eq_neg_of_add_eq_zero_left hcast
  have hn : (2 : ZMod p)^(2^m) ≠ 1 := by
    intro hh
    rw [hP, ZMod.neg_one_eq_one_iff] at hh
    exact hh.elim hp.ne_one hp2
  have hOrd : orderOf (2 : ZMod p) = 2^(m+1) :=
    orderOf_eq_prime_pow hn (by rw [pow_succ (2 : ℕ), pow_mul, hP]; simp)
  have hd := ZMod.orderOf_dvd_card_sub_one h2nz
  rw [hOrd] at hd
  refine ⟨hd, ?_⟩
  have hcast' : (2 : ZMod (p^2))^(2^m) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hP' : (2 : ZMod (p^2))^(2^m) = -1 := eq_neg_of_add_eq_zero_left hcast'
  have hb : (2 : ZMod (p^2))^(2^(m+1)) = 1 := by
    rw [pow_succ (2 : ℕ), pow_mul, hP']
    simp
  have h' : (2 : ZMod (p^2))^(p-1) = 1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,pow_mul,hb,one_pow]
  have hm : 1 ≡ 2^(p-1) [MOD p^2] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using h'.symm
  exact hm.dvd'

theorem target_lemma : lemma_warren_bray_fermat_square_implies_wieferich_spec := by
  intro m p hp h
  exact (fermat_square_reduction m p hp h).2

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
