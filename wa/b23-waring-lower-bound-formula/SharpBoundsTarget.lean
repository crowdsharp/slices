/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b23-waring-lower-bound-formula/ (or sharded slices/wa/b23-waring-lower-bound-formula/; exclude .lake/) -/

import Mathlib

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every `k ≥ 1`, the integer `n = 2^k * (3^k / 2^k) - 1`
    requires at least `2^k + (3^k / 2^k) - 2` `k`-th powers (`C = 1` exact Euler formula). -/
def B23WaringLowerBoundFormulaBound (C : ℝ) : Prop :=
  C = 1 ∧ ∀ (k s : ℕ) (a : Fin s → ℕ), 1 ≤ k →
    (∑ i : Fin s, (a i) ^ k) = 2 ^ k * (3 ^ k / 2 ^ k) - 1 →
    2 ^ k + (3 ^ k / 2 ^ k) - 2 ≤ s

end SharpBounds

namespace SharpBounds

private theorem countSmallPowers {s k : ℕ} (a : Fin s → ℕ) (hk : 0 < k)
    (ha : ∀ i, a i < 3) (t : Finset (Fin s)) :
    ∃ u v : ℕ, u + v ≤ t.card ∧ (∑ i ∈ t, a i ^ k) = u + 2^k*v := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨u, v, hcard, hsum⟩ := ih
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, hsum]
    have h := ha i
    interval_cases hval : a i
    · exact ⟨u, v, by omega, by simp [Nat.ne_of_gt hk]⟩
    · exact ⟨u+1, v, by omega, by simp; omega⟩
    · exact ⟨u, v+1, by omega, by ring⟩

theorem target_bound : B23WaringLowerBoundFormulaBound 1 := by
  refine ⟨rfl, ?_⟩
  intro k s a hk hs
  have hp : 0 < (2:ℕ)^k := by positivity
  have hq : 1 ≤ (3:ℕ)^k / 2^k := by
    apply (Nat.le_div_iff_mul_le hp).2
    simpa using (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)
  have hmul : (2:ℕ)^k * (3^k / 2^k) ≤ 3^k := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self (3^k) (2^k)
  have hw : (2:ℕ)^k * (3^k / 2^k) - 1 < 3^k := by
    have : 0 < (3:ℕ)^k := by positivity
    omega
  have ha (i : Fin s) : a i < 3 := by
    by_contra! h
    have hle : a i ^ k ≤ ∑ j : Fin s, a j ^ k :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (a j ^ k)) (Finset.mem_univ i)
    have hpow := Nat.pow_le_pow_left h k
    omega
  obtain ⟨u,v,hcard,hsum⟩ := countSmallPowers a (by omega : 0 < k) ha Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  rw [hs] at hsum
  generalize hd : (2:ℕ)^k = D at *
  generalize hquo : (3:ℕ)^k / D = Q at *
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Q ≠ 0)
  simp only [Nat.succ_eq_add_one] at hsum
  have hv : v ≤ q := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (d+1) (show q+1 ≤ v by omega)
    have hpos : 0 < (d+1)*(q+1) := by positivity
    omega
  have hm := Nat.mul_le_mul_left d hv
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, one_mul, mul_one] at hsum ⊢
  omega

end SharpBounds
#print axioms SharpBounds.target_bound
