import Goldbach.WheelJointCertificates

/-! Positive finite count certificates yield the paper's same-witness targets.
These implications do not supply the missing uniform numerical positivity. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

theorem even_good_joint_of_count_pos {N R ra rb : ℕ} (hN : 28 ≤ N) (heven : N % 2 = 0)
    (P : Finset ℕ)
    (hpos : 0 < cleanJointCount N 1 6 (6+evenRho N) (evenLength N) P R ra rb) :
    ∃ a b, Targets.OddGood N a b ∧ JointCaps a b R ra rb ∧ (a*b).Coprime 6 := by
  obtain ⟨t,ht,havoid,hclean⟩ := exists_cleanJoint_of_positive_lower N 1 6 (6+evenRho N)
    (evenLength N) R ra rb P le_rfl (by exact_mod_cast hpos)
  have hw := even_wheel hN heven (by omega : 1 ≤ t+1) (by omega : t+1 ≤ evenLength N)
  have hshift : 6*(t+1)+evenRho N=6*t+(6+evenRho N) := by omega
  simp only [hshift] at hw
  simp only [cleanJoint, one_mul] at hclean
  refine ⟨6*t+(6+evenRho N),N-(6*t+(6+evenRho N)),?_,hclean.2,hw.2.2.2.2.2⟩
  refine ⟨⟨?_,?_,hw.1,hclean.1⟩,?_,?_,hw.2.2.2.1,hw.2.2.2.2.1⟩ <;>
    have ha := hw.2.1 <;> have hb := hw.2.2.1 <;> omega

theorem odd_good_joint_of_count_pos {N R ra rb : ℕ} (hN : 27 ≤ N) (hodd : N % 2 = 1)
    (P : Finset ℕ)
    (hpos : 0 < cleanJointCount N 2 6 (6+oddRho N) (oddLength N) P R ra rb) :
    ∃ a b, GoodPair N (2*a) b ∧ (2*a) % 4 = 2 ∧ 7 ≤ a ∧ 5 ≤ b ∧ b % 2 = 1 ∧
      JointCaps a b R ra rb ∧ (a*b).Coprime 6 := by
  obtain ⟨t,ht,havoid,hclean⟩ := exists_cleanJoint_of_positive_lower N 2 6 (6+oddRho N)
    (oddLength N) R ra rb P le_rfl (by exact_mod_cast hpos)
  have hw := odd_wheel hN hodd (by omega : 1 ≤ t+1) (by omega : t+1 ≤ oddLength N)
  have hshift : 6*(t+1)+oddRho N=6*t+(6+oddRho N) := by omega
  simp only [hshift] at hw
  have hgood := goodPair_odd_bucket (by have h := hw.2.1; omega : 0 < 6*t+(6+oddRho N))
    (by have h := hw.2.2.1; omega : 0 < N-2*(6*t+(6+oddRho N))) hw.1 hclean.1
    (hw.2.2.2.2.2.of_dvd_right (by decide : 2 ∣ 6))
  exact ⟨6*t+(6+oddRho N),N-2*(6*t+(6+oddRho N)),hgood,hw.2.2.2.1,
    hw.2.1,hw.2.2.1,hw.2.2.2.2.1,hclean.2,hw.2.2.2.2.2⟩

theorem even_targets_of_positive_joint_bound {N : ℕ} (hN : 28 ≤ N) (heven : N % 2 = 0)
    (P : Finset ℕ) {B : ℝ}
    (hbound : B ≤ (cleanJointCount N 1 6 (6+evenRho N) (evenLength N) P 5 3 3 : ℝ))
    (hpos : 0 < B) :
    CurrentTargets.EvenFiveAt N ∧ CurrentTargets.EvenThreeThreeAt N ∧ CurrentTargets.AllSixAt N := by
  have hn : 0 < cleanJointCount N 1 6 (6+evenRho N) (evenLength N) P 5 3 3 := by
    exact_mod_cast (lt_of_lt_of_le hpos hbound)
  obtain ⟨a,b,hgood,hcaps,h6⟩ := even_good_joint_of_count_pos hN heven P hn
  have hf : CurrentTargets.EvenFiveAt N := ⟨a,b,hgood,hcaps.1,fun _ => h6⟩
  refine ⟨hf,?_,CurrentTargets.evenFive_implies_allSix hf⟩
  exact ⟨a,b,hgood,⟨hgood.1.1,hcaps.2.1⟩,⟨hgood.1.2.1,hcaps.2.2⟩,fun _ => h6⟩

theorem odd_target_of_positive_joint_bound {N : ℕ} (hN : 27 ≤ N) (hodd : N % 2 = 1)
    (P : Finset ℕ) {B : ℝ}
    (hbound : B ≤ (cleanJointCount N 2 6 (6+oddRho N) (oddLength N) P 5 3 3 : ℝ))
    (hpos : 0 < B) : CurrentTargets.OddJointAt N := by
  have hn : 0 < cleanJointCount N 2 6 (6+oddRho N) (oddLength N) P 5 3 3 := by
    exact_mod_cast (lt_of_lt_of_le hpos hbound)
  obtain ⟨a,b,hgood,ha4,ha,hb,hb2,hcaps,h6⟩ := odd_good_joint_of_count_pos hN hodd P hn
  exact CurrentTargets.oddJoint_of_bucket hgood (by omega) (by omega) (by omega) hb2 hcaps (fun _ => h6)

end SelbergCounting
end Goldbach
