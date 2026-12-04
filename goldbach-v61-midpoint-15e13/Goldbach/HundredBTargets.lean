import Goldbach.HundredBJointCount

/-! Unconditional target witnesses for 40000000000<=N<=100000000000.
This range theorem does not assert the unbounded manuscript theorem. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
namespace FortyBillion
namespace HundredBillion
open ArithmeticSupports SelbergCounting

theorem even_range_joint_witness {N : ℕ} (hN : 40000000000 ≤ N) (hmax : N ≤ 100000000000) (he : N%2=0) :
    ∃ a b, Targets.OddGood N a b ∧ JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 := by
  exact even_good_joint_of_count_pos (by omega) he primes.toFinset
    (by have := even_clean_count_ge hN hmax he; omega)

theorem odd_range_joint_witness {N : ℕ} (hN : 40000000000 ≤ N) (hmax : N ≤ 100000000000) (ho : N%2=1) :
    ∃ a b, GoodPair N (2*a) b ∧ (2*a)%4=2 ∧ 7 ≤ a ∧ 5 ≤ b ∧ b%2=1 ∧
      JointCaps a b 5 3 3 ∧ (a*b).Coprime 6 := by
  exact odd_good_joint_of_count_pos (by omega) ho primes.toFinset
    (by have := odd_clean_count_ge hN hmax ho; omega)

theorem even_range_targets {N : ℕ} (hN : 40000000000 ≤ N) (hmax : N ≤ 100000000000) (he : N%2=0) :
    CurrentTargets.EvenFiveAt N ∧ CurrentTargets.EvenThreeThreeAt N ∧ CurrentTargets.AllSixAt N := by
  apply even_targets_of_positive_joint_bound (by omega) he primes.toFinset
    (B:=4276989) (by exact_mod_cast even_clean_count_ge hN hmax he)
  norm_num

theorem odd_range_target {N : ℕ} (hN : 40000000000 ≤ N) (hmax : N ≤ 100000000000) (ho : N%2=1) :
    CurrentTargets.OddJointAt N := by
  apply odd_target_of_positive_joint_bound (by omega) ho primes.toFinset
    (B:=4276989) (by exact_mod_cast odd_clean_count_ge hN hmax ho)
  norm_num

theorem range_all_six {N : ℕ} (hN : 40000000000 ≤ N) (hmax : N ≤ 100000000000) :
    CurrentTargets.AllSixAt N := by
  rcases Nat.mod_two_eq_zero_or_one N with he | ho
  · exact (even_range_targets hN hmax he).2.2
  · obtain ⟨a,b,hgood,_,_,_,hcap,_⟩ := odd_range_target hN hmax ho
    exact ⟨a,b,hgood,hcap⟩

theorem even_range_P2P3 {N : ℕ} (hN : 40000000000 ≤ N) (hmax : N ≤ 100000000000) (he : N%2=0) :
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

theorem extended_even_targets {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 100000000000) (he : N%2=0) :
    CurrentTargets.EvenFiveAt N ∧ CurrentTargets.EvenThreeThreeAt N ∧ CurrentTargets.AllSixAt N := by
  by_cases h : N ≤ 40000000000
  · exact FortyBillion.extended_even_targets hN h he
  · exact even_range_targets (by omega) hmax he

theorem extended_odd_target {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 100000000000) (ho : N%2=1) :
    CurrentTargets.OddJointAt N := by
  by_cases h : N ≤ 40000000000
  · exact FortyBillion.extended_odd_target hN h ho
  · exact odd_range_target (by omega) hmax ho

theorem extended_all_six {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 100000000000) :
    CurrentTargets.AllSixAt N := by
  by_cases h : N ≤ 40000000000
  · exact FortyBillion.extended_all_six hN h
  · exact range_all_six (by omega) hmax

theorem extended_even_P2P3 {N : ℕ} (hN : 1000000 ≤ N) (hmax : N ≤ 100000000000) (he : N%2=0) :
    ∃ a b, Targets.OddGood N a b ∧ (a*b).Coprime 6 ∧ AlmostPrime 2 a ∧ AlmostPrime 3 b := by
  by_cases h : N ≤ 40000000000
  · exact FortyBillion.extended_even_P2P3 hN h he
  · exact even_range_P2P3 (by omega) hmax he

theorem bounded_main_through_one_hundred_billion :
    (∀ N : ℕ, 1000000 ≤ N → N ≤ 100000000000 → N%2=0 →
      CurrentTargets.EvenFiveAt N ∧ CurrentTargets.EvenThreeThreeAt N) ∧
    (∀ N : ℕ, 1000000 ≤ N → N ≤ 100000000000 → CurrentTargets.AllSixAt N) ∧
    (∀ N : ℕ, 1000000 ≤ N → N ≤ 100000000000 → N%2=1 → CurrentTargets.OddJointAt N) := by
  exact ⟨fun _ hn hm he => ⟨(extended_even_targets hn hm he).1,(extended_even_targets hn hm he).2.1⟩,
    fun _ hn hm => extended_all_six hn hm,fun _ hn hm ho => extended_odd_target hn hm ho⟩

end HundredBillion
end FortyBillion
end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
