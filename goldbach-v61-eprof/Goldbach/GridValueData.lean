import Goldbach.CornerCertified

/-! Concrete revision-4 grid components. Every exported endpoint is checked
with ordinary kernel reduction; the export script is not trusted as a proof. -/
namespace Goldbach
namespace RankinSeries
namespace GridValues
open FixedPoint Evaluation Logarithm

def einNumeral : ℕ → Interval
  | 0 => ⟨703491248801813,703491248801845⟩
  | 1 => ⟨993324434624998,993324434625034⟩
  | 2 => ⟨1317902151454395,1317902151454431⟩
  | 3 => ⟨1682555063497159,1682555063497191⟩
  | 4 => ⟨2093519562627893,2093519562627929⟩
  | 5 => ⟨2558100654872192,2558100654872228⟩
  | 6 => ⟨3084865227684275,3084865227684307⟩
  | 7 => ⟨3683871510540401,3683871510540437⟩
  | 8 => ⟨4366941674548568,4366941674548604⟩
  | 9 => ⟨5147985874095098,5147985874095130⟩
  | 10 => ⟨6043387659858617,6043387659858653⟩
  | 11 => ⟨7072462641726463,7072462641726499⟩
  | 12 => ⟨8258004617055766,8258004617055798⟩
  | 13 => ⟨9626936182261505,9626936182261541⟩
  | 14 => ⟨11211084207616783,11211084207616820⟩
  | 15 => ⟨13048104589173484,13048104589173516⟩
  | _ => exact (10^15) 0

def expNumeral : ℕ → Interval
  | 0 => ⟨1822118800390508,1822118800390509⟩
  | 1 => ⟨2225540928492467,2225540928492468⟩
  | 2 => ⟨2718281828459045,2718281828459046⟩
  | 3 => ⟨3320116922736547,3320116922736548⟩
  | 4 => ⟨4055199966844674,4055199966844675⟩
  | 5 => ⟨4953032424395114,4953032424395115⟩
  | 6 => ⟨6049647464412946,6049647464412947⟩
  | 7 => ⟨7389056098930650,7389056098930651⟩
  | 8 => ⟨9025013499434120,9025013499434121⟩
  | 9 => ⟨11023176380641601,11023176380641602⟩
  | 10 => ⟨13463738035001690,13463738035001691⟩
  | 11 => ⟨16444646771097049,16444646771097050⟩
  | 12 => ⟨20085536923187667,20085536923187668⟩
  | 13 => ⟨24532530197109348,24532530197109349⟩
  | 14 => ⟨29964100047397013,29964100047397014⟩
  | 15 => ⟨36598234443677987,36598234443677988⟩
  | _ => exact (10^15) 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ein_block_0 :
    einNumeral 0 = einEval (10^15) (alphaInput 0) ∧
    einNumeral 1 = einEval (10^15) (alphaInput 1) ∧
    einNumeral 2 = einEval (10^15) (alphaInput 2) ∧
    einNumeral 3 = einEval (10^15) (alphaInput 3) := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ein_block_1 :
    einNumeral 4 = einEval (10^15) (alphaInput 4) ∧
    einNumeral 5 = einEval (10^15) (alphaInput 5) ∧
    einNumeral 6 = einEval (10^15) (alphaInput 6) ∧
    einNumeral 7 = einEval (10^15) (alphaInput 7) := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ein_block_2 :
    einNumeral 8 = einEval (10^15) (alphaInput 8) ∧
    einNumeral 9 = einEval (10^15) (alphaInput 9) ∧
    einNumeral 10 = einEval (10^15) (alphaInput 10) ∧
    einNumeral 11 = einEval (10^15) (alphaInput 11) := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ein_block_3 :
    einNumeral 12 = einEval (10^15) (alphaInput 12) ∧
    einNumeral 13 = einEval (10^15) (alphaInput 13) ∧
    einNumeral 14 = einEval (10^15) (alphaInput 14) ∧
    einNumeral 15 = einEval (10^15) (alphaInput 15) := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem exp_block_0 :
    expNumeral 0 = Corner.expValue (alphaInput 0) ∧
    expNumeral 1 = Corner.expValue (alphaInput 1) ∧
    expNumeral 2 = Corner.expValue (alphaInput 2) ∧
    expNumeral 3 = Corner.expValue (alphaInput 3) := by
  simp only [Corner.expValue,logTwo_eq]
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem exp_block_1 :
    expNumeral 4 = Corner.expValue (alphaInput 4) ∧
    expNumeral 5 = Corner.expValue (alphaInput 5) ∧
    expNumeral 6 = Corner.expValue (alphaInput 6) ∧
    expNumeral 7 = Corner.expValue (alphaInput 7) := by
  simp only [Corner.expValue,logTwo_eq]
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem exp_block_2 :
    expNumeral 8 = Corner.expValue (alphaInput 8) ∧
    expNumeral 9 = Corner.expValue (alphaInput 9) ∧
    expNumeral 10 = Corner.expValue (alphaInput 10) ∧
    expNumeral 11 = Corner.expValue (alphaInput 11) := by
  simp only [Corner.expValue,logTwo_eq]
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem exp_block_3 :
    expNumeral 12 = Corner.expValue (alphaInput 12) ∧
    expNumeral 13 = Corner.expValue (alphaInput 13) ∧
    expNumeral 14 = Corner.expValue (alphaInput 14) ∧
    expNumeral 15 = Corner.expValue (alphaInput 15) := by
  simp only [Corner.expValue,logTwo_eq]
  decide

theorem einNumeral_eq {i : ℕ} (hi : i < 16) :
    einNumeral i = einEval (10^15) (alphaInput i) := by
  interval_cases i
  · exact ein_block_0.1
  · exact ein_block_0.2.1
  · exact ein_block_0.2.2.1
  · exact ein_block_0.2.2.2
  · exact ein_block_1.1
  · exact ein_block_1.2.1
  · exact ein_block_1.2.2.1
  · exact ein_block_1.2.2.2
  · exact ein_block_2.1
  · exact ein_block_2.2.1
  · exact ein_block_2.2.2.1
  · exact ein_block_2.2.2.2
  · exact ein_block_3.1
  · exact ein_block_3.2.1
  · exact ein_block_3.2.2.1
  · exact ein_block_3.2.2.2

theorem expNumeral_eq {i : ℕ} (hi : i < 16) :
    expNumeral i = Corner.expValue (alphaInput i) := by
  interval_cases i
  · exact exp_block_0.1
  · exact exp_block_0.2.1
  · exact exp_block_0.2.2.1
  · exact exp_block_0.2.2.2
  · exact exp_block_1.1
  · exact exp_block_1.2.1
  · exact exp_block_1.2.2.1
  · exact exp_block_1.2.2.2
  · exact exp_block_2.1
  · exact exp_block_2.2.1
  · exact exp_block_2.2.2.1
  · exact exp_block_2.2.2.2
  · exact exp_block_3.1
  · exact exp_block_3.2.1
  · exact exp_block_3.2.2.1
  · exact exp_block_3.2.2.2

theorem einNumeral_sound {i : ℕ} (hi : i < 16) :
    Contains (10^15) (einNumeral i) (ein (Revision4.alpha i)) := by
  rw [einNumeral_eq hi]
  exact ein_grid_sound (by norm_num) hi

theorem expNumeral_sound {i : ℕ} (hi : i < 16) :
    Contains (10^15) (expNumeral i) (Real.exp (Revision4.alpha i)) := by
  rw [expNumeral_eq hi]
  exact exp_input_sound (alphaInput_sound i) (alphaInput_assertions hi).1 (alphaInput_assertions hi).2

end GridValues
end RankinSeries
end Goldbach
