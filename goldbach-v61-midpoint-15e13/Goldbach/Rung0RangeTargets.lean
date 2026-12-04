import Goldbach.Rung0JointCount

/-! Unconditional target witnesses for 1000000<=N<=3240000.
This range theorem does not assert the unbounded manuscript theorem. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open ArithmeticSupports SelbergCounting

theorem even_range_joint_witness {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) (he : N%2=0) :
    ∃ a b, Targets.OddGood N a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 := by
  exact even_good_joint_of_count_pos (by omega) he primes.toFinset
    (by have := even_clean_count_ge hN hmax he; omega)

theorem odd_range_joint_witness {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) (ho : N%2=1) :
    ∃ a b, GoodPair N (2*a) b ∧ (2*a)%4=2 ∧ 7 ≤ a ∧ 5 ≤ b ∧ b%2=1 ∧
      JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 := by
  exact odd_good_joint_of_count_pos (by omega) ho primes.toFinset
    (by have := odd_clean_count_ge hN hmax ho; omega)

theorem even_range_targets {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) (he : N%2=0) :
    CurrentTargets.EvenFiveAt N ∧ CurrentTargets.EvenThreeThreeAt N ∧ CurrentTargets.AllSixAt N := by
  apply even_targets_of_positive_joint_bound (by omega) he primes.toFinset
    (B:=127) (by exact_mod_cast even_clean_count_ge hN hmax he)
  norm_num

theorem odd_range_target {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) (ho : N%2=1) :
    CurrentTargets.OddJointAt N := by
  apply odd_target_of_positive_joint_bound (by omega) ho primes.toFinset
    (B:=64) (by exact_mod_cast odd_clean_count_ge hN hmax ho)
  norm_num

theorem range_all_six {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) :
    CurrentTargets.AllSixAt N := by
  rcases Nat.mod_two_eq_zero_or_one N with he | ho
  · exact (even_range_targets hN hmax he).2.2
  · obtain ⟨a,b,hgood,_,_,_,hcap,_⟩ := odd_range_target hN hmax ho
    exact ⟨a,b,hgood,hcap⟩

theorem even_range_P2P4 {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) (he : N%2=0) :
    Targets.OddCapsAt N 2 4 :=
  CurrentTargets.evenFive_implies_P2P4 (even_range_targets hN hmax he).1

theorem even_range_P2P3 {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 3240000) (he : N%2=0) :
    ∃ a b, Targets.OddGood N a b ∧ (a*b).Coprime 6 ∧ AlmostPrime 2 a ∧ AlmostPrime 3 b := by
  obtain ⟨a,b,hg,hc,h6⟩ := even_range_joint_witness hN hmax he
  have hsum : bigOmega a+bigOmega b ≤ 5 := by
    rw [← bigOmega_mul hg.1.1.ne' hg.1.2.1.ne']
    exact hc.1
  by_cases ha : bigOmega a ≤ 2
  · exact ⟨a,b,hg,h6,⟨hg.1.1,ha⟩,⟨hg.1.2.1,hc.2.2⟩⟩
  · have hb : bigOmega b ≤ 2 := by omega
    have hg' : Targets.OddGood N b a :=
      ⟨goodPair_symm hg.1,hg.2.2.1,hg.2.1,hg.2.2.2.2,hg.2.2.2.1⟩
    exact ⟨b,a,hg',by simpa only [mul_comm] using h6,⟨hg.1.2.1,hb⟩,⟨hg.1.1,hc.2.1⟩⟩

theorem bounded_main_above_million :
    (∀ N : ℕ, 1000000 ≤ N → N ≤ 3240000 → N%2=0 →
      CurrentTargets.EvenFiveAt N ∧ CurrentTargets.EvenThreeThreeAt N) ∧
    (∀ N : ℕ, 1000000 ≤ N → N ≤ 3240000 → CurrentTargets.AllSixAt N) ∧
    (∀ N : ℕ, 1000000 ≤ N → N ≤ 3240000 → N%2=1 → CurrentTargets.OddJointAt N) := by
  exact ⟨fun _ hn hm he => ⟨(even_range_targets hn hm he).1,(even_range_targets hn hm he).2.1⟩,
    fun _ hn hm => range_all_six hn hm,fun _ hn hm ho => odd_range_target hn hm ho⟩

end Rung0
end LogGridDP
end Goldbach
