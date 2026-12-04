import TwinJacobsthal.Pass163CommonChecks
import TwinJacobsthal.Pass163Check00
import TwinJacobsthal.Pass163Check01
import TwinJacobsthal.Pass163Check02
import TwinJacobsthal.Pass163Check03
import TwinJacobsthal.Pass163Check04
import TwinJacobsthal.Pass163Check05
import TwinJacobsthal.Pass163Check06
import TwinJacobsthal.Pass163Check07
import TwinJacobsthal.Pass163Check08
import TwinJacobsthal.Pass163Check09
import TwinJacobsthal.Pass163Check10
import TwinJacobsthal.Pass163Check11
import TwinJacobsthal.Pass163Check12
import TwinJacobsthal.Pass163Check13
import TwinJacobsthal.Pass163Assembly
import TwinJacobsthal.Pass163StageAgreement

namespace TwinJacobsthal.Pass163
set_option maxRecDepth 14000
set_option maxHeartbeats 0

private theorem link0 : StageAgreement candidateSchedule
    (sliceSchedule 0 lower0 upper0 emptyPacked carry0) 0 :=
  candidate_slice_link rfl rfl (Or.inl rfl) rfl

private theorem link1 : StageAgreement candidateSchedule
    (sliceSchedule 1 lower1 upper1 carry0 carry1) 1 :=
  candidate_slice_link rfl rfl (Or.inr rfl) rfl

private theorem link2 : StageAgreement candidateSchedule
    (sliceSchedule 2 lower2 upper2 carry1 carry2) 2 :=
  candidate_slice_link rfl rfl (Or.inr rfl) rfl

private theorem link3 : StageAgreement candidateSchedule
    (sliceSchedule 3 lower3 upper3 carry2 carry3) 3 :=
  candidate_slice_link rfl rfl (Or.inr rfl) rfl

private theorem link4 : StageAgreement candidateSchedule
    (sliceSchedule 4 lower4 upper4 carry3 carry4) 4 :=
  candidate_slice_link rfl rfl (Or.inr rfl) rfl

private theorem link5 : StageAgreement candidateSchedule
    (sliceSchedule 5 lower5 upper5 carry4 carry5) 5 :=
  candidate_slice_link rfl rfl (Or.inr rfl) rfl

private theorem link6 : StageAgreement candidateSchedule
    (sliceSchedule 6 lower6 upper6 carry5 carry6) 6 :=
  candidate_slice_link rfl rfl (Or.inr rfl) rfl

private theorem link7 : StageAgreement candidateSchedule
    (sliceSchedule 7 lower7 upper7 carry6 carry7) 7 :=
  candidate_slice_link rfl rfl (Or.inr rfl) rfl

private theorem link8 : StageAgreement candidateSchedule
    (sliceSchedule 8 lower8 upper8 carry7 carry8) 8 :=
  candidate_slice_link rfl rfl (Or.inr rfl) rfl

private theorem link9 : StageAgreement candidateSchedule
    (sliceSchedule 9 lower9 upper9 carry8 carry9) 9 :=
  candidate_slice_link rfl rfl (Or.inr rfl) rfl

private theorem link10 : StageAgreement candidateSchedule
    (sliceSchedule 10 lower10 upper10 carry9 carry10) 10 :=
  candidate_slice_link rfl rfl (Or.inr rfl) rfl

private theorem link11 : StageAgreement candidateSchedule
    (sliceSchedule 11 lower11 upper11 carry10 carry11) 11 :=
  candidate_slice_link rfl rfl (Or.inr rfl) rfl

private theorem link12 : StageAgreement candidateSchedule
    (sliceSchedule 12 lower12 upper12 carry11 carry12) 12 :=
  candidate_slice_link rfl rfl (Or.inr rfl) rfl

private theorem link13 : StageAgreement candidateSchedule
    (sliceSchedule 13 lower13 emptyPacked carry12 emptyPacked) 13 :=
  candidate_slice_link rfl rfl (Or.inr rfl) rfl

theorem candidate_certified : candidateSchedule.Certified 13 := by
  refine candidate_certificate_of_checks (fun _ ht hu => checked_seed ht hu) checked_tail ?_ ?_ ?_
  · intro n hn t ht hs
    interval_cases n
    · exact link0.lower_step (checkedLower0 ht hs)
    · exact link1.lower_step (checkedLower1 ht hs)
    · exact link2.lower_step (checkedLower2 ht hs)
    · exact link3.lower_step (checkedLower3 ht hs)
    · exact link4.lower_step (checkedLower4 ht hs)
    · exact link5.lower_step (checkedLower5 ht hs)
    · exact link6.lower_step (checkedLower6 ht hs)
    · exact link7.lower_step (checkedLower7 ht hs)
    · exact link8.lower_step (checkedLower8 ht hs)
    · exact link9.lower_step (checkedLower9 ht hs)
    · exact link10.lower_step (checkedLower10 ht hs)
    · exact link11.lower_step (checkedLower11 ht hs)
    · exact link12.lower_step (checkedLower12 ht hs)
    · exact link13.lower_step (checkedLower13 ht hs)
  · intro n hn
    interval_cases n
    · exact link0.upper_suffix checkedUpper0
    · exact link1.upper_suffix checkedUpper1
    · exact link2.upper_suffix checkedUpper2
    · exact link3.upper_suffix checkedUpper3
    · exact link4.upper_suffix checkedUpper4
    · exact link5.upper_suffix checkedUpper5
    · exact link6.upper_suffix checkedUpper6
    · exact link7.upper_suffix checkedUpper7
    · exact link8.upper_suffix checkedUpper8
    · exact link9.upper_suffix checkedUpper9
    · exact link10.upper_suffix checkedUpper10
    · exact link11.upper_suffix checkedUpper11
    · exact link12.upper_suffix checkedUpper12
  · intro n hn t ht hu
    interval_cases n
    · exact link0.carry (checkedCarry0 ht hu)
    · exact link1.carry (checkedCarry1 ht hu)
    · exact link2.carry (checkedCarry2 ht hu)
    · exact link3.carry (checkedCarry3 ht hu)
    · exact link4.carry (checkedCarry4 ht hu)
    · exact link5.carry (checkedCarry5 ht hu)
    · exact link6.carry (checkedCarry6 ht hu)
    · exact link7.carry (checkedCarry7 ht hu)
    · exact link8.carry (checkedCarry8 ht hu)
    · exact link9.carry (checkedCarry9 ht hu)
    · exact link10.carry (checkedCarry10 ht hu)
    · exact link11.carry (checkedCarry11 ht hu)
    · exact link12.carry (checkedCarry12 ht hu)

end TwinJacobsthal.Pass163
