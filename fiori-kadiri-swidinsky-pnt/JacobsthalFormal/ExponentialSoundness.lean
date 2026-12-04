import JacobsthalFormal.ExponentialRemainder

set_option maxRecDepth 200000

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators
noncomputable section

def expTerm (u : ℝ) (k : ℕ) : ℝ := u ^ k / (Nat.factorial k : ℝ)
def expSum (u : ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, expTerm u i

theorem expTerm_succ (u : ℝ) (k : ℕ) :
    expTerm u (k+1) = expTerm u k * u / (k+1 : ℕ) := by
  unfold expTerm
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  have hf : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hf, hk] <;> ring_nf <;> simp

theorem expSum_succ (u : ℝ) (k : ℕ) : expSum u (k+1) = expSum u k + expTerm u k :=
  Finset.sum_range_succ _ _

theorem encloses_expTaylorLoop {u : NIV} {x : ℝ} (hu : Encloses u x)
    (fuel : ℕ) {k : ℕ} {term tot c : NIV}
    (ht : Encloses term (expTerm x k)) (hs : Encloses tot (expSum x (k+1)))
    (hc : NIV.expTaylorLoop u (k+1) fuel term tot = some c) :
    Encloses c (expSum x (k+fuel+1)) := by
  induction fuel generalizing k term tot c with
  | zero =>
    have htc : tot = c := Option.some.inj
      ((NIV.expTaylorLoop.eq_1 u (k+1) term tot).symm.trans hc)
    subst c
    simpa only [Nat.add_zero] using hs
  | succ fuel ih =>
    have hstep := (NIV.expTaylorLoop.eq_2 u (k+1) term tot fuel).symm.trans hc
    cases hn : NIV.divChecked (NIV.mul term u) (NIV.ofNat (k+1)) with
    | none => simp only [hn, reduceCtorEq] at hstep
    | some next =>
      have hnext : Encloses next (expTerm x (k+1)) := by
        rw [expTerm_succ]
        exact encloses_div (encloses_mul ht hu) (encloses_ofNat _) hn
      have hsum : Encloses (NIV.add tot next) (expSum x (k+1+1)) := by
        rw [expSum_succ]
        exact encloses_add hs hnext
      have hcnext : NIV.expTaylorLoop u (k+1+1) fuel next (NIV.add tot next) = some c := by
        simpa only [hn] using hstep
      have h := ih hnext hsum hcnext
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem encloses_squareN {v : NIV} {x : ℝ} (hv : Encloses v x) (n : ℕ) :
    Encloses (NIV.squareN v n) (x ^ (2 ^ n)) := by
  induction n generalizing v x with
  | zero => simpa [NIV.squareN] using hv
  | succ n ih =>
    have h := ih (encloses_mul hv hv)
    have he : (x*x) ^ (2^n) = x ^ (2^(n+1)) := by
      rw [← pow_two, ← pow_mul]
      congr 1
      rw [pow_succ, Nat.mul_comm]
    rw [he] at h
    exact h

theorem encloses_exp_small {u tot : NIV} {x : ℝ} (hu : Encloses u x)
    (hx : x ≤ 1 / 20)
    (hc : NIV.expTaylorLoop u 1 16 (NIV.ofNat 1) (NIV.ofNat 1) = some tot) :
    Encloses (⟨tot.lo, tot.hi + 2⟩ : NIV) (Real.exp x) := by
  apply encloses_exp_padding hu.nonneg hx
  have ht : Encloses (NIV.ofNat 1) (expTerm x 0) := by simpa [expTerm] using encloses_ofNat 1
  have hs : Encloses (NIV.ofNat 1) (expSum x (0+1)) := by
    simpa [expSum, expTerm] using encloses_ofNat 1
  exact encloses_expTaylorLoop hu 16 ht hs hc

theorem encloses_exp_reduction (n : ℕ) :
    Encloses (⟨n / 2048, (n + 2047) / 2048⟩ : NIV)
      ((n : ℝ) / ivScale / 2048) := by
  have hb := floor_ceil_scaled n 2048 (by decide)
  have he : (n : ℝ) / ivScale / 2048 * ivScale = (n : ℝ) / 2048 := by
    field_simp [scale_pos.ne']
    ring
  constructor
  · change ((n / 2048 : ℕ) : ℝ) ≤ (n : ℝ) / ivScale / 2048 * ivScale
    rw [he]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2048)).mpr hb.1
  · change (n : ℝ) / ivScale / 2048 * ivScale ≤ (((n + 2047) / 2048 : ℕ) : ℝ)
    rw [he]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2048)).mpr hb.2

theorem encloses_expPosScalar {n : ℕ} {c : NIV}
    (hc : NIV.expPosScalar n = some c) : Encloses c (Real.exp ((n : ℝ) / ivScale)) := by
  unfold NIV.expPosScalar at hc
  dsimp only at hc
  split at hc
  next => contradiction
  next hg =>
    have hg' : (n + 2047) / 2048 < ivScale / 20 := by simpa using hg
    let u : NIV := ⟨n / 2048, (n + 2047) / 2048⟩
    have hu := encloses_exp_reduction n
    have hx : (n : ℝ) / ivScale / 2048 ≤ 1 / 20 := by
      have hh : (((n + 2047) / 2048 : ℕ) : ℝ) < (ivScale : ℝ) / 20 := by
        have he : ((ivScale / 20 : ℕ) : ℝ) = (ivScale : ℝ) / 20 := by norm_num [ivScale]
        rw [← he]
        exact_mod_cast hg'
      have hp := scale_pos
      have hupper := hu.2
      dsimp at hupper
      nlinarith
    cases ht : NIV.expTaylorLoop u 1 16 (NIV.ofNat 1) (NIV.ofNat 1) with
    | none => simp only [show u = ⟨n / 2048, (n + 2047) / 2048⟩ from rfl] at ht; simp [ht] at hc
    | some tot =>
      change (match NIV.expTaylorLoop u 1 16 (NIV.ofNat 1) (NIV.ofNat 1) with
        | none => none
        | some tot => some (NIV.squareN ⟨tot.lo, tot.hi + 2⟩ 11)) = some c at hc
      rw [ht] at hc
      cases hc
      have h := encloses_squareN (encloses_exp_small hu hx ht) 11
      have he : (Real.exp ((n : ℝ) / ivScale / 2048)) ^ (2 ^ 11) =
          Real.exp ((n : ℝ) / ivScale) := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num <;> ring
      rwa [he] at h

theorem encloses_expPos {a c : NIV} {x : ℝ} (ha : Encloses a x)
    (hc : NIV.expPos a = some c) : Encloses c (Real.exp x) := by
  unfold NIV.expPos at hc
  cases hl : NIV.expPosScalar a.lo with
  | none => simp [hl] at hc
  | some lo =>
    cases hh : NIV.expPosScalar a.hi with
    | none => simp [hh] at hc
    | some hi =>
      rw [hl, hh] at hc
      obtain ⟨cl, ch⟩ := mkChecked_values hc
      have hlo := encloses_expPosScalar hl
      have hhi := encloses_expPosScalar hh
      have hxl : (a.lo : ℝ) / ivScale ≤ x := (div_le_iff₀ scale_pos).mpr ha.1
      have hxh : x ≤ (a.hi : ℝ) / ivScale := (le_div_iff₀ scale_pos).mpr ha.2
      constructor
      · change (c.lo : ℝ) ≤ Real.exp x * ivScale
        rw [cl]
        exact hlo.1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxl) scale_pos.le)
      · change Real.exp x * ivScale ≤ (c.hi : ℝ)
        rw [ch]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxh) scale_pos.le).trans hhi.2

theorem encloses_expNeg {a c : NIV} {x : ℝ} (ha : Encloses a x)
    (hc : NIV.expNeg a = some c) : Encloses c (Real.exp (-x)) := by
  unfold NIV.expNeg at hc
  cases he : NIV.expPos a with
  | none => simp [he] at hc
  | some e =>
    rw [he] at hc
    simpa only [Real.exp_neg, one_div, Nat.cast_one] using
      encloses_div (encloses_ofNat 1) (encloses_expPos ha he) hc

end
end JacobsthalFormal
