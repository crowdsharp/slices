import Goldbach.Rung7DeletedScore

/-! Actual eighth-stage wheels and witnesses, using the computed source
parameters and the newly certified deletion budgets. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung7
namespace Budget
open ArithmeticSupports SelbergCounting LogGridDP.Rung0

theorem source_N_ge_million {N : ℕ} (hN : sourceBottom≤(N : ℝ)) : 1000000≤N := by
  have h : (1000000 : ℝ)≤N := (show (1000000 : ℝ)≤sourceBottom by norm_num [sourceBottom]).trans hN
  exact_mod_cast h

theorem even_clean_count_lower {N : ℕ} (hN : sourceBottom≤(N : ℝ))
    (hmax : (N : ℝ)≤sourceTop) (he : N%2=0) :
    (7/1000 : ℝ)*((evenLength N : ℝ)*goldbachDensity N primes.toFinset)≤
      (cleanJointCount N 1 6 (6+evenRho N) (evenLength N) primes.toFinset 5 3 3 : ℝ) := by
  have hn := source_N_ge_million hN
  have hw (t : ℕ) (ht : t<evenLength N) := even_wheel (by omega : 28≤N) he
    (by omega : 1≤t+1) (by omega : t+1≤evenLength N)
  have hshift (t : ℕ) : 6*(t+1)+evenRho N=6*t+(6+evenRho N) := by omega
  simp only [hshift] at hw
  apply computed_joint_count_lower N 1 (6+evenRho N) (evenLength N) (by omega) hmax
    (Or.inl rfl) (source_wheel_lengths hN).1 (even_shifted_window (by omega) he)
  · intro t ht
    have h := (hw t ht).2.1
    omega
  · intro t ht
    have h := (hw t ht).2.2.1
    simpa only [one_mul] using (show 0<N-(6*t+(6+evenRho N)) by omega)
  · intro t ht
    simpa only [one_mul] using (hw t ht).2.2.2.2.2

theorem odd_clean_count_lower {N : ℕ} (hN : sourceBottom≤(N : ℝ))
    (hmax : (N : ℝ)≤sourceTop) (ho : N%2=1) :
    (7/1000 : ℝ)*((oddLength N : ℝ)*goldbachDensity N primes.toFinset)≤
      (cleanJointCount N 2 6 (6+oddRho N) (oddLength N) primes.toFinset 5 3 3 : ℝ) := by
  have hn := source_N_ge_million hN
  have hw (t : ℕ) (ht : t<oddLength N) := odd_wheel (by omega : 27≤N) ho
    (by omega : 1≤t+1) (by omega : t+1≤oddLength N)
  have hshift (t : ℕ) : 6*(t+1)+oddRho N=6*t+(6+oddRho N) := by omega
  simp only [hshift] at hw
  apply computed_joint_count_lower N 2 (6+oddRho N) (oddLength N) (by omega) hmax
    (Or.inr rfl) (source_wheel_lengths hN).2 (odd_shifted_window (by omega) ho)
  · intro t ht
    have h := (hw t ht).2.1
    omega
  · intro t ht
    have h := (hw t ht).2.2.1
    omega
  · intro t ht
    exact (hw t ht).2.2.2.2.2

theorem even_clean_count_ge {N : ℕ} (hN : sourceBottom≤(N : ℝ))
    (hmax : (N : ℝ)≤sourceTop) (he : N%2=0) :
    367312≤cleanJointCount N 1 6 (6+evenRho N) (evenLength N) primes.toFinset 5 3 3 := by
  have hd : (32805/164749 : ℝ)≤goldbachDensity N primes.toFinset := by
    rw [← density_exact]
    exact sieveDensity_le_goldbachDensity N (fun p hp => (primes_valid p hp).2)
  have hl : (263523136 : ℝ)≤evenLength N := by exact_mod_cast (source_wheel_lengths hN).1
  have hm := mul_le_mul hl hd (by norm_num : (0 : ℝ)≤32805/164749) (by positivity : (0 : ℝ)≤evenLength N)
  have h := even_clean_count_lower hN hmax he
  have ht : (367311 : ℝ)<(cleanJointCount N 1 6 (6+evenRho N) (evenLength N) primes.toFinset 5 3 3 : ℝ) := by nlinarith
  have hn : 367311<cleanJointCount N 1 6 (6+evenRho N) (evenLength N) primes.toFinset 5 3 3 := by exact_mod_cast ht
  omega

theorem odd_clean_count_ge {N : ℕ} (hN : sourceBottom≤(N : ℝ))
    (hmax : (N : ℝ)≤sourceTop) (ho : N%2=1) :
    367312≤cleanJointCount N 2 6 (6+oddRho N) (oddLength N) primes.toFinset 5 3 3 := by
  have hd : (32805/164749 : ℝ)≤goldbachDensity N primes.toFinset := by
    rw [← density_exact]
    exact sieveDensity_le_goldbachDensity N (fun p hp => (primes_valid p hp).2)
  have hl : (263523136 : ℝ)≤oddLength N := by exact_mod_cast (source_wheel_lengths hN).2
  have hm := mul_le_mul hl hd (by norm_num : (0 : ℝ)≤32805/164749) (by positivity : (0 : ℝ)≤oddLength N)
  have h := odd_clean_count_lower hN hmax ho
  have ht : (367311 : ℝ)<(cleanJointCount N 2 6 (6+oddRho N) (oddLength N) primes.toFinset 5 3 3 : ℝ) := by nlinarith
  have hn : 367311<cleanJointCount N 2 6 (6+oddRho N) (oddLength N) primes.toFinset 5 3 3 := by exact_mod_cast ht
  omega

theorem even_source_joint_witness {N : ℕ} (hN : sourceBottom≤(N : ℝ))
    (hmax : (N : ℝ)≤sourceTop) (he : N%2=0) :
    ∃ a b, Targets.OddGood N a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 := by
  have hn := source_N_ge_million hN
  exact even_good_joint_of_count_pos (by omega) he primes.toFinset
    (by have := even_clean_count_ge hN hmax he; omega)

theorem odd_source_joint_witness {N : ℕ} (hN : sourceBottom≤(N : ℝ))
    (hmax : (N : ℝ)≤sourceTop) (ho : N%2=1) :
    ∃ a b, GoodPair N (2*a) b ∧ (2*a)%4=2 ∧ 7≤a ∧ 5≤b ∧ b%2=1 ∧
      JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 := by
  have hn := source_N_ge_million hN
  exact odd_good_joint_of_count_pos (by omega) ho primes.toFinset
    (by have := odd_clean_count_ge hN hmax ho; omega)

theorem even_source_P2P3 {N : ℕ} (hN : sourceBottom≤(N : ℝ))
    (hmax : (N : ℝ)≤sourceTop) (he : N%2=0) :
    ∃ a b, Targets.OddGood N a b ∧ (a*b).Coprime 6 ∧ AlmostPrime 2 a ∧ AlmostPrime 3 b := by
  obtain ⟨a,b,hg,hc,h6⟩ := even_source_joint_witness hN hmax he
  have hsum : bigOmega a+bigOmega b≤5 := by
    rw [← bigOmega_mul hg.1.1.ne' hg.1.2.1.ne']
    exact hc.1
  by_cases ha : bigOmega a≤2
  · exact ⟨a,b,hg,h6,⟨hg.1.1,ha⟩,⟨hg.1.2.1,hc.2.2⟩⟩
  · have hb : bigOmega b≤2 := by omega
    have hg' : Targets.OddGood N b a :=
      ⟨goodPair_symm hg.1,hg.2.2.1,hg.2.1,hg.2.2.2.2,hg.2.2.2.1⟩
    exact ⟨b,a,hg',by simpa only [mul_comm] using h6,⟨hg.1.2.1,hb⟩,⟨hg.1.1,hc.2.1⟩⟩

end Budget
end Rung7
end SourcePower
end Goldbach
