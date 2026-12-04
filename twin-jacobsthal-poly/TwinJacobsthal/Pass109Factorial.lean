import TwinJacobsthal.Pass105Theta
import TwinJacobsthal.Pass108Global
namespace TwinJacobsthal.Pass109
open scoped BigOperators
noncomputable section

def balance (m : ℕ) := Real.log ((30*m).factorial:ℝ)+Real.log (m.factorial:ℝ)-
  Real.log ((15*m).factorial:ℝ)-Real.log ((10*m).factorial:ℝ)-Real.log ((6*m).factorial:ℝ)

private theorem ceiling_row (a : ℕ) : a+a/30 ≤ a/2+a/3+a/5+1 := by
  have he := (Nat.mod_add_div a 30).symm
  have ht := Nat.mod_lt a (by decide : 0<30)
  omega

private theorem scaled_div (m d k r : ℕ) (hk : 0<k) (hkr : r*k=30) :
    (30*m/d)/k = r*m/d := by
  rw [Nat.div_div_eq_div_mul,show 30*m=r*m*k by rw [←hkr]; ring,Nat.mul_div_mul_right _ _ hk]

private def v (n p : ℕ) := n.factorial.factorization p

theorem valuation_upper (m p : ℕ) (hp : p.Prime) :
    v (30*m) p+v m p≤v (15*m) p+v (10*m) p+v (6*m) p+Nat.log p (30*m) := by
  let k := Nat.log p (30*m)
  let I := Finset.Ico 1 (k+1)
  have hv (n : ℕ) (hn : n≤30*m) : v n p=∑ j ∈ I,n/p^j := by
    letI : Fact p.Prime := ⟨hp⟩
    apply (Nat.factorization_def _ hp).trans
    apply padicValNat_factorial
    exact Nat.lt_succ_of_le (Nat.log_mono_right hn)
  have h (j : ℕ) : 30*m/p^j+m/p^j ≤ 15*m/p^j+10*m/p^j+6*m/p^j+1 := by
    rw [←scaled_div m (p^j) 2 15 (by decide) (by decide),
        ←scaled_div m (p^j) 3 10 (by decide) (by decide),
        ←scaled_div m (p^j) 5 6 (by decide) (by decide),
        ←show (30*m/p^j)/30=m/p^j by simpa using scaled_div m (p^j) 30 1 (by decide) (by decide)]
    exact ceiling_row _
  have S := Finset.sum_le_sum (s:=I) (fun j _ => h j)
  simp only [Finset.sum_add_distrib] at S
  have hc : (∑ _j ∈ I,1)=k := by simp [I]
  rw [hc] at S
  simpa only [hv (30*m) le_rfl,hv m (by omega),hv (15*m) (by omega),hv (10*m) (by omega),hv (6*m) (by omega)] using S

private theorem logfac (n N : ℕ) (h : n≤N) : Real.log (n.factorial:ℝ)=
    ∑ p ∈ (N+1).primesBelow,(v n p:ℝ)*Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    have hd := Nat.mem_primeFactors.mp (show p∈n.factorial.primeFactors from hp)
    exact Nat.mem_primesBelow.mpr ⟨by have := hd.1.dvd_factorial.mp hd.2.1; omega,hd.1⟩
  · intro p; simp

theorem balance_le_psi (m : ℕ) :
    balance m ≤ ∑ p ∈ (30*m+1).primesBelow,(Nat.log p (30*m):ℝ)*Real.log p := by
  let P := (30*m+1).primesBelow
  have H (p : ℕ) (h : p∈P) : ((v (30*m) p:ℝ)+(v m p:ℝ))*Real.log p ≤
      ((v (15*m) p:ℝ)+(v (10*m) p:ℝ)+(v (6*m) p:ℝ)+(Nat.log p (30*m):ℝ))*Real.log p := by
    have hp := Nat.prime_of_mem_primesBelow h
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast valuation_upper m p hp)
      (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
  have hs := Finset.sum_le_sum H
  simp only [add_mul,Finset.sum_add_distrib] at hs
  rw [balance,logfac (30*m) (30*m) le_rfl,logfac m (30*m) (by omega),
    logfac (15*m) (30*m) (by omega),logfac (10*m) (30*m) (by omega),logfac (6*m) (30*m) (by omega)]
  dsimp [P] at hs; linarith only [hs]

end
end TwinJacobsthal.Pass109
