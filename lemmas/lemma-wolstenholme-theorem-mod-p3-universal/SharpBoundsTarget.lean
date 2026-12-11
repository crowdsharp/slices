/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_wolstenholme_theorem_mod_p3_universal/ -/

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Wolstenholme's Universal Cubic Congruence Theorem (p³ | (C(2p, p) − 2) for Every Prime p ≥ 5) (`lemma-wolstenholme-theorem-mod-p3-universal`): Vandermonde's identity C(2p, p) = 2 + ∑_{k=1}^{p−1} C(p, k)² combined with C(p, k) = (p/k) C(p − 1, k − 1) ≡ (−1)^{k−1} p/k (mod p²) reduces ∑ C(p, k)² to p² ∑_{k=1}^{p−1} 1/k² ≡ 0 (mod p³) for p ≥ 5. -/
def lemma_wolstenholme_theorem_mod_p3_universal_spec : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 ≤ p → (p ^ 3) ∣ (Nat.choose (2 * p) p - 2)

private theorem cast_ne_zero {p k : ℕ} (hk : 0 < k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := by
  exact fun h => (not_le_of_gt hkp) (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).1 h))

private theorem choose_square (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k < p) :
    (((p-1).choose k : ℕ) : ZMod p)^2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hn : (↑(k+1) : ZMod p) ≠ 0 := cast_ne_zero (by omega) hk
    have hi := ih (by omega)
    have h := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.choose_succ_right_eq (p-1) k)
    simp only [Nat.cast_mul] at h
    rw [show p-1-k = p-(k+1) by omega, Nat.cast_sub (by omega : k+1 ≤ p),
      ZMod.natCast_self, zero_sub] at h
    have he : (↑((p-1).choose (k+1)) : ZMod p) = -(↑((p-1).choose k) : ZMod p) := by
      apply (mul_right_cancel₀ hn)
      simpa only [mul_neg, neg_mul] using h
    simpa [he] using hi

private theorem quotient_square (p k : ℕ) (hp : p.Prime) (hk : k+1 < p) :
    (↑(p.choose (k+1) / p) : ZMod p)^2 = ((↑(k+1) : ZMod p)⁻¹)^2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hfactor : p * (p.choose (k+1) / p) = p.choose (k+1) :=
    Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) hk)
  have h := Nat.add_one_mul_choose_eq (p-1) k
  rw [show p-1+1 = p by omega, ← hfactor, Nat.mul_assoc] at h
  have hg := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.mul_left_cancel (Nat.Prime.pos hp) h)
  simp only [Nat.cast_mul] at hg
  have hn : (↑(k+1) : ZMod p) ≠ 0 := cast_ne_zero (by omega) hk
  have he : (↑(p.choose (k+1)/p) : ZMod p) =
      (↑((p-1).choose k) : ZMod p) * (↑(k+1) : ZMod p)⁻¹ := by
    rw [hg, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  rw [he, mul_pow, choose_square p k (by omega), one_mul]

private theorem sum_inverse_square (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∑ k ∈ Finset.range (p-1), ((↑(k+1) : ZMod p)⁻¹)^2) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  calc
    _ = ∑ k ∈ Finset.range p, ((k : ZMod p)⁻¹)^2 := by
      conv_rhs =>
        arg 1
        rw [show p = (p-1)+1 by omega]
      rw [Finset.sum_range_succ']
      simp
    _ = ∑ k : Fin p, ((↑(k : ℕ) : ZMod p)⁻¹)^2 :=
      (Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ZMod p)⁻¹)^2) p).symm
    _ = ∑ x : ZMod p, (x⁻¹)^2 := by
      apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
      intro k
      have h : (ZMod.finEquiv p) k = (↑(k : ℕ) : ZMod p) := by
        cases p with
        | zero => exact (Nat.not_lt_zero _ k.isLt).elim
        | succ p => exact (Fin.cast_val_eq_self k).symm
      exact congrArg (fun x : ZMod p => (x⁻¹)^2) h.symm
    _ = ∑ x : ZMod p, x^2 := by
      exact Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ (fun _ => rfl)
    _ = 0 := FiniteField.sum_pow_lt_card_sub_one (ZMod p) 2 (by rw [ZMod.card]; omega)

theorem target_lemma : lemma_wolstenholme_theorem_mod_p3_universal_spec := by
  intro p hp hp5
  let q (k : ℕ) := p.choose (k+1) / p
  have hterms : ∀ k < p-1, p.choose (k+1) = p*q k := by
    intro k hk
    exact (Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))).symm
  have hsum : p ∣ ∑ k ∈ Finset.range (p-1), q k ^ 2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    rw [← sum_inverse_square p hp hp5]
    exact Finset.sum_congr rfl fun k hk => quotient_square p k hp (by have := Finset.mem_range.mp hk; omega)
  have h : (2*p).choose p - 2 = p^2 * ∑ k ∈ Finset.range (p-1), q k ^ 2 := by
    rw [← Nat.sum_range_choose_sq, Finset.sum_range_succ, Nat.choose_self, one_pow]
    conv_lhs =>
      rw [show p = (p-1)+1 by omega, Finset.sum_range_succ']
    simp only [show p - 1 + 1 = p by omega, Nat.choose_zero_right, one_pow]
    rw [show (∑ x ∈ Finset.range (p-1), p.choose (x+1)^2) + 1 + 1 - 2 =
      ∑ x ∈ Finset.range (p-1), p.choose (x+1)^2 by omega, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hterms k (Finset.mem_range.mp hk), mul_pow]
  rw [h, pow_succ]
  exact Nat.mul_dvd_mul_left _ hsum

#print axioms target_lemma

end CrowdSharp.Lemmas
