import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Binary Entropy Binomial Upper Bound:
    for `1 ≤ k < n`, `C(n, k) ≤ C · (n/k)^k · (n/(n-k))^(n-k)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
    (Nat.choose n k : ℝ) ≤
      C * (((n : ℝ) / (k : ℝ)) ^ k) * (((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (n - k))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1/2 : ℝ) := by
  intro n k hk hkn
  let j := n-k
  let p : ℝ := (k:ℝ)/(n:ℝ)
  let q : ℝ := (j:ℝ)/(n:ℝ)
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hkn
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hjR : 0<(j:ℝ) := by exact_mod_cast hj
  have hp : 0<p := div_pos hkR hnR
  have hq : 0<q := div_pos hjR hnR
  have hpq : p+q=1 := by
    dsimp [p,q,j]
    rw [← add_div,Nat.cast_sub hkn.le]
    convert div_self hnR.ne' using 1 <;> ring
  have hqp : q*(k:ℝ)=p*(j:ℝ) := by dsimp [p,q]; ring
  let w (t : ℕ) : ℝ := p^t*q^(n-t)*(n.choose t:ℝ)
  have hnneg (t : ℕ) : 0≤w t :=
    mul_nonneg (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg hq.le _)) (Nat.cast_nonneg _)
  have hkstep : k-1+1=k := by omega
  have hjstep : j-1+1=j := by omega
  have hlIdx : n-(k-1)=j+1 := by dsimp [j]; omega
  have hrIdx : n-(k+1)=j-1 := by dsimp [j]; omega
  have hpstep : p^k=p^(k-1)*p := by conv_lhs => rw [←hkstep,pow_succ]
  have hqstep : q^j=q^(j-1)*q := by conv_lhs => rw [←hjstep,pow_succ]
  have hLchoose : (n.choose (k-1):ℝ)*((j:ℝ)+1)=(n.choose k:ℝ)*(k:ℝ) := by
    have h := Nat.choose_succ_right_eq n (k-1)
    rw [hkstep,hlIdx] at h
    exact_mod_cast h.symm
  have hRchoose : (n.choose (k+1):ℝ)*((k:ℝ)+1)=(n.choose k:ℝ)*(j:ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  have hL : ((j:ℝ)+1)*w (k-1)=(j:ℝ)*w k := by
    change ((j:ℝ)+1)*(p^(k-1)*q^(n-(k-1))*(n.choose (k-1):ℝ)) =
      (j:ℝ)*(p^k*q^j*(n.choose k:ℝ))
    rw [hlIdx,pow_succ q,hpstep]
    calc
      _ = p^(k-1)*q^j*q*((n.choose (k-1):ℝ)*((j:ℝ)+1)) := by ring
      _ = p^(k-1)*q^j*(n.choose k:ℝ)*(q*(k:ℝ)) := by rw [hLchoose]; ring
      _ = _ := by rw [hqp]; ring
  have hR : ((k:ℝ)+1)*w (k+1)=(k:ℝ)*w k := by
    change ((k:ℝ)+1)*(p^(k+1)*q^(n-(k+1))*(n.choose (k+1):ℝ)) =
      (k:ℝ)*(p^k*q^j*(n.choose k:ℝ))
    rw [hrIdx,pow_succ p,hqstep]
    calc
      _ = p^k*q^(j-1)*p*((n.choose (k+1):ℝ)*((k:ℝ)+1)) := by ring
      _ = p^k*q^(j-1)*(n.choose k:ℝ)*(p*(j:ℝ)) := by rw [hRchoose]; ring
      _ = _ := by rw [←hqp]; ring
  have hL' : w k ≤ 2*w (k-1) := by
    refine le_of_mul_le_mul_left ?_ hjR
    rw [←hL]
    have h1 : (1:ℝ)≤(j:ℝ) := by exact_mod_cast hj
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (hnneg (k-1))]
  have hR' : w k ≤ 2*w (k+1) := by
    refine le_of_mul_le_mul_left ?_ hkR
    rw [←hR]
    have h1 : (1:ℝ)≤(k:ℝ) := by exact_mod_cast hk
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (hnneg (k+1))]
  let I : Finset ℕ := {k-1,k,k+1}
  have hI : I ⊆ Finset.range (n+1) := by
    intro x hx
    simp only [I,Finset.mem_insert,Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl|rfl|rfl <;> omega
  have hsum : (∑ i ∈ Finset.range (n+1), w i)=1 := by
    change (∑ i ∈ Finset.range (n+1), p^i*q^(n-i)*(n.choose i:ℝ))=1
    rw [←add_pow,hpq,one_pow]
  have hsmall := Finset.sum_le_sum_of_subset_of_nonneg (f:=w) hI (fun i _ _ => hnneg i)
  have hne1 : k-1≠k := by omega
  have hne2 : k-1≠k+1 := by omega
  have hne3 : k≠k+1 := by omega
  rw [hsum] at hsmall
  simp only [I,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Finset.sum_singleton,
    hne1,hne2,hne3,or_self,not_false_eq_true] at hsmall
  have hw : w k ≤ (1/2 : ℝ) := by linarith
  have hdiv : (n.choose k:ℝ) ≤ (1/2:ℝ)/(p^k*q^j) := by
    apply (le_div_iff₀ (mul_pos (pow_pos hp _) (pow_pos hq _))).mpr
    unfold w at hw
    simpa only [mul_comm] using hw
  have hinv : (p^k*q^j)⁻¹ = ((n:ℝ)/(k:ℝ))^k * ((n:ℝ)/(j:ℝ))^j := by
    rw [mul_inv,←inv_pow,←inv_pow]
    simp only [p,q,inv_div]
  rw [div_eq_mul_inv,hinv] at hdiv
  simpa only [mul_assoc,j] using hdiv

theorem entropy_coefficient_floor {C : ℝ} (h : target_pred C) : (1/2:ℝ)≤C := by
  have hh := h 2 1 (by decide) (by decide)
  norm_num [show Nat.choose 2 1 = 2 by decide] at hh
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

set_option pp.fullNames true in
#print axioms SharpBounds.entropy_coefficient_floor
