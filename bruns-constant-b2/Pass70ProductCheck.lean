import Pass70Prefix
import Pass70PrimeCheck

namespace TwinBrunSieve.Certificate70

theorem ceil_step {p : ℕ} (hp : 3 ≤ p) (u : ℕ) :
    (u : ℝ)/1000000000000000 * prefixFactor p ≤ (nextUpper u p : ℝ)/1000000000000000 := by
  let a := u*(p*(p-2))
  let b := (p-1)^2
  have hb : 0 < b := by exact pow_pos (by omega : 0 < p-1) 2
  have hdiv : a ≤ ((a+(b-1))/b)*b := by
    have h := Nat.mod_add_div (a+(b-1)) b
    have hm := Nat.mod_lt (a+(b-1)) hb
    rw [Nat.mul_comm b] at h
    omega
  have hcast : (u : ℝ)*((p:ℝ)*(p-2)) ≤ (nextUpper u p : ℝ)*((p:ℝ)-1)^2 := by
    change u*(p*(p-2)) ≤ nextUpper u p*(p-1)^2 at hdiv
    have h : ((u*(p*(p-2)) : ℕ) : ℝ) ≤ ((nextUpper u p*(p-1)^2 : ℕ):ℝ) := by exact_mod_cast hdiv
    push_cast [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_sub (by omega : 1 ≤ p)] at h
    exact h
  have hr : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < ((p:ℝ)-1)^2 := sq_pos_of_pos (by linarith)
  rw [prefixFactor, if_neg (by omega : p ≠ 2), ← mul_div_assoc, div_le_iff₀ hd]
  linarith only [hcast]

theorem step_upper {p n u : ℕ} (hprev : n < p) (hp : certifiedPrime p = true)
    (hu : twinPrefix n ≤ (u:ℝ)/1000000000000000) :
    twinPrefix p ≤ (nextUpper u p : ℝ)/1000000000000000 := by
  have hprime := certifiedPrime_sound hp
  have hge : 5 ≤ p := by
    simp only [certifiedPrime,Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1.1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [twinPrefix_step, if_pos hprime]
  exact (mul_le_mul_of_nonneg_right ((twinPrefix_antitone (by omega : n ≤ k)).trans hu)
    (factor_unit_interval hprime).1.le).trans (ceil_step (by omega) u)

theorem checkSegment_sound {endN endU : ℕ} (ps : List ℕ) {n u : ℕ}
    (h : checkSegment endN endU ps n u = true) (hu : twinPrefix n ≤ (u:ℝ)/1000000000000000) :
    twinPrefix endN ≤ (endU:ℝ)/1000000000000000 := by
  induction ps generalizing n u with
  | nil =>
    simp only [checkSegment, decide_eq_true_eq] at h
    have hv : (u:ℝ) ≤ endU := by exact_mod_cast h.2
    exact ((twinPrefix_antitone h.1).trans hu).trans (by linarith)
  | cons p ps ih =>
    simp only [checkSegment, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ih h.2 (step_upper h.1.1 h.1.2 hu)

theorem initial_prefix : twinPrefix 3 ≤ (750000000000000:ℝ)/1000000000000000 := by
  norm_num [twinPrefix, Finset.prod_range_succ, prefixFactor, Nat.prime_three, Nat.not_prime_one, Nat.not_prime_zero]

end TwinBrunSieve.Certificate70
