import JacobsthalFormal.FastSharpLogEvaluatorV226
import Mathlib.Tactic.NormNum.Prime

/-! Kernel-checked 16-term chunks, combined into one original 512-term certificate.
Separate modules keep each completed block available during later checks. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000
namespace JacobsthalFormal
open JacobsthalLean

private theorem niv_add_assoc (a b c : NIV) :
    NIV.add (NIV.add a b) c = NIV.add a (NIV.add b c) := by
  cases a; cases b; cases c
  simp [NIV.add, Nat.add_assoc]

private theorem weightedBlock_add (start n m : ℕ) :
    mertensWeightedBlockEval start (n + m) = (do
      let a ← mertensWeightedBlockEval start n
      let b ← mertensWeightedBlockEval (start + n) m
      pure (NIV.add a b)) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, mertensWeightedBlockEval]
    cases h : mertensWeightedBlockEval start n with
    | none => simp [h]
    | some v => cases v; simp [h, NIV.add, NIV.ofNat]
  | succ m ih =>
    change ((mertensWeightedBlockEval start (n + m)).bind fun a =>
      (mertensWeightedTermEval (start + (n + m))).bind fun c => some (NIV.add a c)) =
      ((mertensWeightedBlockEval start n).bind fun a =>
        ((mertensWeightedBlockEval (start + n) m).bind fun b =>
          (mertensWeightedTermEval ((start + n) + m)).bind fun c => some (NIV.add b c)).bind
            fun b => some (NIV.add a b))
    rw [ih]
    cases ha : mertensWeightedBlockEval start n with
    | none => simp [ha]
    | some a =>
      cases hb : mertensWeightedBlockEval (start + n) m with
      | none => simp [ha, hb]
      | some b =>
        cases hc : mertensWeightedTermEval (start + (n + m)) with
        | none => simp [ha, hb, hc, Nat.add_assoc]
        | some c => simp [ha, hb, hc, Nat.add_assoc, niv_add_assoc]

private theorem weightedBlock_append {start n m : ℕ} {a b : NIV}
    (ha : mertensWeightedBlockEval start n = some a)
    (hb : mertensWeightedBlockEval (start + n) m = some b) :
    mertensWeightedBlockEval start (n + m) = some (NIV.add a b) := by
  rw [weightedBlock_add, ha, hb]
  rfl


private theorem mwChunk_1536 :
    mertensWeightedBlockEval 1536 16 = some ⟨6148867165087, 6148867165089⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1552 :
    mertensWeightedBlockEval 1552 16 = some ⟨9073414782158, 9073414782161⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1568 :
    mertensWeightedBlockEval 1568 16 = some ⟨8881246367473, 8881246367476⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1584 :
    mertensWeightedBlockEval 1584 16 = some ⟨2893850997333, 2893850997334⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1600 :
    mertensWeightedBlockEval 1600 16 = some ⟨11435004509816, 11435004509820⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1616 :
    mertensWeightedBlockEval 1616 16 = some ⟨8430505139011, 8430505139014⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1632 :
    mertensWeightedBlockEval 1632 16 = some ⟨2763351685940, 2763351685941⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1648 :
    mertensWeightedBlockEval 1648 16 = some ⟨5384748693145, 5384748693147⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1664 :
    mertensWeightedBlockEval 1664 16 = some ⟨5336621660611, 5336621660613⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1680 :
    mertensWeightedBlockEval 1680 16 = some ⟨2595256431409, 2595256431410⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1696 :
    mertensWeightedBlockEval 1696 16 = some ⟨7712129771452, 7712129771455⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1712 :
    mertensWeightedBlockEval 1712 16 = some ⟨5028576007225, 5028576007227⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1728 :
    mertensWeightedBlockEval 1728 16 = some ⟨4947894865084, 4947894865086⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1744 :
    mertensWeightedBlockEval 1744 16 = some ⟨7295946144708, 7295946144711⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1760 :
    mertensWeightedBlockEval 1760 16 = some ⟨0, 0⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1776 :
    mertensWeightedBlockEval 1776 16 = some ⟨9414708057351, 9414708057355⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1792 :
    mertensWeightedBlockEval 1792 16 = some ⟨2312325666350, 2312325666351⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1808 :
    mertensWeightedBlockEval 1808 16 = some ⟨4549034235156, 4549034235158⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1824 :
    mertensWeightedBlockEval 1824 16 = some ⟨2242083827904, 2242083827905⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1840 :
    mertensWeightedBlockEval 1840 16 = some ⟨2205948441529, 2205948441530⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1856 :
    mertensWeightedBlockEval 1856 16 = some ⟨6490468055832, 6490468055835⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1872 :
    mertensWeightedBlockEval 1872 16 = some ⟨6425954755790, 6425954755793⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1888 :
    mertensWeightedBlockEval 1888 16 = some ⟨4205574135144, 4205574135146⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1904 :
    mertensWeightedBlockEval 1904 16 = some ⟨4144001434922, 4144001434924⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1920 :
    mertensWeightedBlockEval 1920 16 = some ⟨4056253600801, 4056253600803⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1936 :
    mertensWeightedBlockEval 1936 16 = some ⟨3986575613436, 3986575613438⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1952 :
    mertensWeightedBlockEval 1952 16 = some ⟨0, 0⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1968 :
    mertensWeightedBlockEval 1968 16 = some ⟨3889138839692, 3889138839694⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1984 :
    mertensWeightedBlockEval 1984 16 = some ⟨7647634677004, 7647634677008⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2000 :
    mertensWeightedBlockEval 2000 16 = some ⟨3777644187245, 3777644187247⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2016 :
    mertensWeightedBlockEval 2016 16 = some ⟨5576159649252, 5576159649255⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2032 :
    mertensWeightedBlockEval 2032 16 = some ⟨1833773981110, 1833773981111⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwBlock3_prefix_1 :
    mertensWeightedBlockEval 1536 16 = some ⟨6148867165087, 6148867165089⟩ := by
  exact mwChunk_1536

private theorem mwBlock3_prefix_2 :
    mertensWeightedBlockEval 1536 32 = some ⟨15222281947245, 15222281947250⟩ := by
  exact @weightedBlock_append 1536 16 16 ⟨6148867165087, 6148867165089⟩ ⟨9073414782158, 9073414782161⟩ mwBlock3_prefix_1 mwChunk_1552

private theorem mwBlock3_prefix_3 :
    mertensWeightedBlockEval 1536 48 = some ⟨24103528314718, 24103528314726⟩ := by
  exact @weightedBlock_append 1536 32 16 ⟨15222281947245, 15222281947250⟩ ⟨8881246367473, 8881246367476⟩ mwBlock3_prefix_2 mwChunk_1568

private theorem mwBlock3_prefix_4 :
    mertensWeightedBlockEval 1536 64 = some ⟨26997379312051, 26997379312060⟩ := by
  exact @weightedBlock_append 1536 48 16 ⟨24103528314718, 24103528314726⟩ ⟨2893850997333, 2893850997334⟩ mwBlock3_prefix_3 mwChunk_1584

private theorem mwBlock3_prefix_5 :
    mertensWeightedBlockEval 1536 80 = some ⟨38432383821867, 38432383821880⟩ := by
  exact @weightedBlock_append 1536 64 16 ⟨26997379312051, 26997379312060⟩ ⟨11435004509816, 11435004509820⟩ mwBlock3_prefix_4 mwChunk_1600

private theorem mwBlock3_prefix_6 :
    mertensWeightedBlockEval 1536 96 = some ⟨46862888960878, 46862888960894⟩ := by
  exact @weightedBlock_append 1536 80 16 ⟨38432383821867, 38432383821880⟩ ⟨8430505139011, 8430505139014⟩ mwBlock3_prefix_5 mwChunk_1616

private theorem mwBlock3_prefix_7 :
    mertensWeightedBlockEval 1536 112 = some ⟨49626240646818, 49626240646835⟩ := by
  exact @weightedBlock_append 1536 96 16 ⟨46862888960878, 46862888960894⟩ ⟨2763351685940, 2763351685941⟩ mwBlock3_prefix_6 mwChunk_1632

private theorem mwBlock3_prefix_8 :
    mertensWeightedBlockEval 1536 128 = some ⟨55010989339963, 55010989339982⟩ := by
  exact @weightedBlock_append 1536 112 16 ⟨49626240646818, 49626240646835⟩ ⟨5384748693145, 5384748693147⟩ mwBlock3_prefix_7 mwChunk_1648

private theorem mwBlock3_prefix_9 :
    mertensWeightedBlockEval 1536 144 = some ⟨60347611000574, 60347611000595⟩ := by
  exact @weightedBlock_append 1536 128 16 ⟨55010989339963, 55010989339982⟩ ⟨5336621660611, 5336621660613⟩ mwBlock3_prefix_8 mwChunk_1664

private theorem mwBlock3_prefix_10 :
    mertensWeightedBlockEval 1536 160 = some ⟨62942867431983, 62942867432005⟩ := by
  exact @weightedBlock_append 1536 144 16 ⟨60347611000574, 60347611000595⟩ ⟨2595256431409, 2595256431410⟩ mwBlock3_prefix_9 mwChunk_1680

private theorem mwBlock3_prefix_11 :
    mertensWeightedBlockEval 1536 176 = some ⟨70654997203435, 70654997203460⟩ := by
  exact @weightedBlock_append 1536 160 16 ⟨62942867431983, 62942867432005⟩ ⟨7712129771452, 7712129771455⟩ mwBlock3_prefix_10 mwChunk_1696

private theorem mwBlock3_prefix_12 :
    mertensWeightedBlockEval 1536 192 = some ⟨75683573210660, 75683573210687⟩ := by
  exact @weightedBlock_append 1536 176 16 ⟨70654997203435, 70654997203460⟩ ⟨5028576007225, 5028576007227⟩ mwBlock3_prefix_11 mwChunk_1712

private theorem mwBlock3_prefix_13 :
    mertensWeightedBlockEval 1536 208 = some ⟨80631468075744, 80631468075773⟩ := by
  exact @weightedBlock_append 1536 192 16 ⟨75683573210660, 75683573210687⟩ ⟨4947894865084, 4947894865086⟩ mwBlock3_prefix_12 mwChunk_1728

private theorem mwBlock3_prefix_14 :
    mertensWeightedBlockEval 1536 224 = some ⟨87927414220452, 87927414220484⟩ := by
  exact @weightedBlock_append 1536 208 16 ⟨80631468075744, 80631468075773⟩ ⟨7295946144708, 7295946144711⟩ mwBlock3_prefix_13 mwChunk_1744

private theorem mwBlock3_prefix_15 :
    mertensWeightedBlockEval 1536 240 = some ⟨87927414220452, 87927414220484⟩ := by
  exact @weightedBlock_append 1536 224 16 ⟨87927414220452, 87927414220484⟩ ⟨0, 0⟩ mwBlock3_prefix_14 mwChunk_1760

private theorem mwBlock3_prefix_16 :
    mertensWeightedBlockEval 1536 256 = some ⟨97342122277803, 97342122277839⟩ := by
  exact @weightedBlock_append 1536 240 16 ⟨87927414220452, 87927414220484⟩ ⟨9414708057351, 9414708057355⟩ mwBlock3_prefix_15 mwChunk_1776

private theorem mwBlock3_prefix_17 :
    mertensWeightedBlockEval 1536 272 = some ⟨99654447944153, 99654447944190⟩ := by
  exact @weightedBlock_append 1536 256 16 ⟨97342122277803, 97342122277839⟩ ⟨2312325666350, 2312325666351⟩ mwBlock3_prefix_16 mwChunk_1792

private theorem mwBlock3_prefix_18 :
    mertensWeightedBlockEval 1536 288 = some ⟨104203482179309, 104203482179348⟩ := by
  exact @weightedBlock_append 1536 272 16 ⟨99654447944153, 99654447944190⟩ ⟨4549034235156, 4549034235158⟩ mwBlock3_prefix_17 mwChunk_1808

private theorem mwBlock3_prefix_19 :
    mertensWeightedBlockEval 1536 304 = some ⟨106445566007213, 106445566007253⟩ := by
  exact @weightedBlock_append 1536 288 16 ⟨104203482179309, 104203482179348⟩ ⟨2242083827904, 2242083827905⟩ mwBlock3_prefix_18 mwChunk_1824

private theorem mwBlock3_prefix_20 :
    mertensWeightedBlockEval 1536 320 = some ⟨108651514448742, 108651514448783⟩ := by
  exact @weightedBlock_append 1536 304 16 ⟨106445566007213, 106445566007253⟩ ⟨2205948441529, 2205948441530⟩ mwBlock3_prefix_19 mwChunk_1840

private theorem mwBlock3_prefix_21 :
    mertensWeightedBlockEval 1536 336 = some ⟨115141982504574, 115141982504618⟩ := by
  exact @weightedBlock_append 1536 320 16 ⟨108651514448742, 108651514448783⟩ ⟨6490468055832, 6490468055835⟩ mwBlock3_prefix_20 mwChunk_1856

private theorem mwBlock3_prefix_22 :
    mertensWeightedBlockEval 1536 352 = some ⟨121567937260364, 121567937260411⟩ := by
  exact @weightedBlock_append 1536 336 16 ⟨115141982504574, 115141982504618⟩ ⟨6425954755790, 6425954755793⟩ mwBlock3_prefix_21 mwChunk_1872

private theorem mwBlock3_prefix_23 :
    mertensWeightedBlockEval 1536 368 = some ⟨125773511395508, 125773511395557⟩ := by
  exact @weightedBlock_append 1536 352 16 ⟨121567937260364, 121567937260411⟩ ⟨4205574135144, 4205574135146⟩ mwBlock3_prefix_22 mwChunk_1888

private theorem mwBlock3_prefix_24 :
    mertensWeightedBlockEval 1536 384 = some ⟨129917512830430, 129917512830481⟩ := by
  exact @weightedBlock_append 1536 368 16 ⟨125773511395508, 125773511395557⟩ ⟨4144001434922, 4144001434924⟩ mwBlock3_prefix_23 mwChunk_1904

private theorem mwBlock3_prefix_25 :
    mertensWeightedBlockEval 1536 400 = some ⟨133973766431231, 133973766431284⟩ := by
  exact @weightedBlock_append 1536 384 16 ⟨129917512830430, 129917512830481⟩ ⟨4056253600801, 4056253600803⟩ mwBlock3_prefix_24 mwChunk_1920

private theorem mwBlock3_prefix_26 :
    mertensWeightedBlockEval 1536 416 = some ⟨137960342044667, 137960342044722⟩ := by
  exact @weightedBlock_append 1536 400 16 ⟨133973766431231, 133973766431284⟩ ⟨3986575613436, 3986575613438⟩ mwBlock3_prefix_25 mwChunk_1936

private theorem mwBlock3_prefix_27 :
    mertensWeightedBlockEval 1536 432 = some ⟨137960342044667, 137960342044722⟩ := by
  exact @weightedBlock_append 1536 416 16 ⟨137960342044667, 137960342044722⟩ ⟨0, 0⟩ mwBlock3_prefix_26 mwChunk_1952

private theorem mwBlock3_prefix_28 :
    mertensWeightedBlockEval 1536 448 = some ⟨141849480884359, 141849480884416⟩ := by
  exact @weightedBlock_append 1536 432 16 ⟨137960342044667, 137960342044722⟩ ⟨3889138839692, 3889138839694⟩ mwBlock3_prefix_27 mwChunk_1968

private theorem mwBlock3_prefix_29 :
    mertensWeightedBlockEval 1536 464 = some ⟨149497115561363, 149497115561424⟩ := by
  exact @weightedBlock_append 1536 448 16 ⟨141849480884359, 141849480884416⟩ ⟨7647634677004, 7647634677008⟩ mwBlock3_prefix_28 mwChunk_1984

private theorem mwBlock3_prefix_30 :
    mertensWeightedBlockEval 1536 480 = some ⟨153274759748608, 153274759748671⟩ := by
  exact @weightedBlock_append 1536 464 16 ⟨149497115561363, 149497115561424⟩ ⟨3777644187245, 3777644187247⟩ mwBlock3_prefix_29 mwChunk_2000

private theorem mwBlock3_prefix_31 :
    mertensWeightedBlockEval 1536 496 = some ⟨158850919397860, 158850919397926⟩ := by
  exact @weightedBlock_append 1536 480 16 ⟨153274759748608, 153274759748671⟩ ⟨5576159649252, 5576159649255⟩ mwBlock3_prefix_30 mwChunk_2016

private theorem mwBlock3_prefix_32 :
    mertensWeightedBlockEval 1536 512 = some ⟨160684693378970, 160684693379037⟩ := by
  exact @weightedBlock_append 1536 496 16 ⟨158850919397860, 158850919397926⟩ ⟨1833773981110, 1833773981111⟩ mwBlock3_prefix_31 mwChunk_2032

theorem mwBlock3_checked : mertensWeightedBlockEval 1536 512 = some mwBlock3 :=
  mwBlock3_prefix_32

end JacobsthalFormal
