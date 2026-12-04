import TwinJacobsthal.Pass100VTail
import Mathlib.NumberTheory.Padics.PadicVal.Basic
open scoped BigOperators
namespace TwinJacobsthal.Pass100
noncomputable section

private theorem floor_row (a : ℕ) :
    a/2+a/3+a/5 ≤ a+a/30 := by
  have he : a=a%30+30*(a/30) := (Nat.mod_add_div a 30).symm
  generalize hk : a/30=k at he ⊢
  have ht := Nat.mod_lt a (by decide : 0<30)
  generalize hr : a%30=r at he ht
  omega

private theorem scaled_div (m d k r : ℕ) (hk : 0<k) (hkr : r*k=30) :
    (30*m/d)/k = r*m/d := by
  rw [Nat.div_div_eq_div_mul,show 30*m=r*m*k by rw [← hkr]; ring,
      Nat.mul_div_mul_right _ _ hk]

private def val (n p : ℕ) := n.factorial.factorization p

private theorem factorial_row (m p : ℕ) (hp : p.Prime) :
    (if 5*m < p ∧ p ≤ 30*m then 1 else 0)+val (15*m) p+val (10*m) p+val (6*m) p ≤
      val (30*m) p+val m p := by
  let I := Finset.Ico 1 (30*m+2)
  let row (j : ℕ) := 30*m/p^j
  have hv (n : ℕ) (h : n≤30*m) : val n p=∑ j ∈ I, n/p^j := by
    letI : Fact p.Prime := ⟨hp⟩
    apply (Nat.factorization_def _ hp).trans
    apply padicValNat_factorial
    exact lt_of_le_of_lt (Nat.log_le_self _ _) (by omega)
  have hc (j : ℕ) : (if j=1 ∧ 5*m<p ∧ p≤30*m then 1 else 0)+
      15*m/p^j+10*m/p^j+6*m/p^j ≤ 30*m/p^j+m/p^j := by
    rw [← scaled_div m (p^j) 2 15 (by decide) (by decide),
        ← scaled_div m (p^j) 3 10 (by decide) (by decide),
        ← scaled_div m (p^j) 5 6 (by decide) (by decide),
        ← show (30*m/p^j)/30 = m/p^j by simpa using scaled_div m (p^j) 30 1 (by decide) (by decide)]
    split_ifs with hh
    · obtain ⟨rfl,hlo,hhi⟩ := hh
      rw [pow_one]
      have ha : 1≤30*m/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hhi)
      have hb : 30*m/p<6 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      omega
    · simpa using floor_row (30*m/p^j)
  have h := Finset.sum_le_sum (s:=I) (fun j _ => hc j)
  simp only [Finset.sum_add_distrib] at h
  have he : (∑ j ∈ I, if j=1 ∧ 5*m<p ∧ p≤30*m then 1 else 0) =
      (if 5*m<p ∧ p≤30*m then 1 else 0 : ℕ) := by
    by_cases hh : 5*m<p ∧ p≤30*m
    · simp [hh,I,Finset.sum_ite_eq',Nat.le_refl]
    · simp [hh]
  rw [he] at h
  simpa only [hv (15*m) (by omega), hv (10*m) (by omega),hv (6*m) (by omega),
    hv (30*m) le_rfl,hv m (by omega)] using h

private theorem logfac (n N : ℕ) (h : n≤N) : Real.log (n.factorial:ℝ)=
    ∑ p ∈ (N+1).primesBelow,(val n p:ℝ)*Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    have hd := Nat.mem_primeFactors.mp (show p∈n.factorial.primeFactors from hp)
    exact Nat.mem_primesBelow.mpr ⟨by have := hd.1.dvd_factorial.mp hd.2.1; omega,hd.1⟩
  · intro p; simp

theorem theta_thirty_step (m : ℕ) : primeLogBefore (30*m+1)-primeLogBefore (5*m+1) ≤
    Real.log ((30*m).factorial:ℝ)+Real.log (m.factorial:ℝ)-Real.log ((15*m).factorial:ℝ)-
      Real.log ((10*m).factorial:ℝ)-Real.log ((6*m).factorial:ℝ) := by
  let P := (30*m+1).primesBelow
  have hf : P.filter (fun p => ¬5*m<p) = (5*m+1).primesBelow := by
    ext p
    simp only [Finset.mem_filter,Nat.mem_primesBelow, P]
    constructor
    · rintro ⟨⟨_,hp⟩,hh⟩; exact ⟨by omega,hp⟩
    · rintro ⟨hh,hp⟩; exact ⟨⟨by omega,hp⟩,by omega⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not P (fun p => 5*m<p) (fun p : ℕ => Real.log p)
  rw [hf] at hsplit
  have hp (p : ℕ) (h : p ∈ P) := factorial_row m p (Nat.prime_of_mem_primesBelow h)
  have hc (p : ℕ) (h : p ∈ P) :
      (if 5*m<p then Real.log p else 0) + (val (15*m) p:ℝ)*Real.log p+
        (val (10*m) p:ℝ)*Real.log p+(val (6*m) p:ℝ)*Real.log p ≤
      (val (30*m) p:ℝ)*Real.log p+(val m p:ℝ)*Real.log p := by
    have hv := hp p h
    have hle : p ≤ 30*m := Nat.le_of_lt_succ (Nat.lt_of_mem_primesBelow h)
    simp only [hle,and_true] at hv
    have hn := Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast (Nat.prime_of_mem_primesBelow h).one_lt.le)
    split_ifs at hv ⊢ <;> push_cast at * <;> exact_mod_cast (by
      have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr hv) hn
      push_cast at hh
      linarith only [hh] : _)
  have hh := Finset.sum_le_sum hc
  simp only [Finset.sum_add_distrib] at hh
  rw [← Finset.sum_filter] at hh
  rw [logfac (30*m) _ le_rfl,logfac m (30*m) (by omega),logfac (15*m) (30*m) (by omega),
      logfac (10*m) (30*m) (by omega),logfac (6*m) (30*m) (by omega)]
  unfold primeLogBefore
  dsimp [P] at hh hsplit
  linarith only [hh,hsplit]

end
end TwinJacobsthal.Pass100
