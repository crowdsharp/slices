import JacobsthalFormal.Mod6WheelEvaluatorV227
import Mathlib.Tactic.NormNum.Prime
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


private theorem mwChunk_3584 : mertensWeightedBlockEval 3584 16 = some ⟨634333431306, 634333431307⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3600 : mertensWeightedBlockEval 3600 16 = some ⟨1257471633394, 1257471633396⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3616 : mertensWeightedBlockEval 3616 16 = some ⟨1872877342578, 1872877342581⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3632 : mertensWeightedBlockEval 3632 16 = some ⟨1238076209846, 1238076209848⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3648 : mertensWeightedBlockEval 3648 16 = some ⟨613012841529, 613012841530⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3664 : mertensWeightedBlockEval 3664 16 = some ⟨1825273327581, 1825273327584⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3680 : mertensWeightedBlockEval 3680 16 = some ⟨603067499794, 603067499795⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3696 : mertensWeightedBlockEval 3696 16 = some ⟨1798821519029, 1798821519032⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3712 : mertensWeightedBlockEval 3712 16 = some ⟨1186736971803, 1186736971805⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3728 : mertensWeightedBlockEval 3728 16 = some ⟨1178989348328, 1178989348330⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3744 : mertensWeightedBlockEval 3744 16 = some ⟨0, 0⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3760 : mertensWeightedBlockEval 3760 16 = some ⟨1742399756034, 1742399756037⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3776 : mertensWeightedBlockEval 3776 16 = some ⟨576954467477, 576954467478⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3792 : mertensWeightedBlockEval 3792 16 = some ⟨1714918214184, 1714918214187⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3808 : mertensWeightedBlockEval 3808 16 = some ⟨1129636893048, 1129636893050⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3824 : mertensWeightedBlockEval 3824 16 = some ⟨561776389290, 561776389291⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3840 : mertensWeightedBlockEval 3840 16 = some ⟨1671102581788, 1671102581791⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3856 : mertensWeightedBlockEval 3856 16 = some ⟨553606233772, 553606233773⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3872 : mertensWeightedBlockEval 3872 16 = some ⟨1098646457963, 1098646457965⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3888 : mertensWeightedBlockEval 3888 16 = some ⟨546671373817, 546671373818⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3904 : mertensWeightedBlockEval 3904 16 = some ⟨2161038022100, 2161038022104⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3920 : mertensWeightedBlockEval 3920 16 = some ⟨1609805857493, 1609805857496⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3936 : mertensWeightedBlockEval 3936 16 = some ⟨1064357272640, 1064357272642⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3952 : mertensWeightedBlockEval 3952 16 = some ⟨526644706658, 526644706659⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3968 : mertensWeightedBlockEval 3968 16 = some ⟨0, 0⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3984 : mertensWeightedBlockEval 3984 16 = some ⟨521198582706, 521198582707⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_4000 : mertensWeightedBlockEval 4000 16 = some ⟨2068203013109, 2068203013113⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_4016 : mertensWeightedBlockEval 4016 16 = some ⟨1539331067477, 1539331067480⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_4032 : mertensWeightedBlockEval 4032 16 = some ⟨0, 0⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_4048 : mertensWeightedBlockEval 4048 16 = some ⟨1517978661176, 1517978661179⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_4064 : mertensWeightedBlockEval 4064 16 = some ⟨1000967332697, 1000967332699⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_4080 : mertensWeightedBlockEval 4080 16 = some ⟨993620747278, 993620747280⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwBlock7_prefix_1 : mertensWeightedBlockEval 3584 16 = some ⟨634333431306, 634333431307⟩ := by
  exact mwChunk_3584

private theorem mwBlock7_prefix_2 : mertensWeightedBlockEval 3584 32 = some ⟨1891805064700, 1891805064703⟩ := by
  exact @weightedBlock_append 3584 16 16 ⟨634333431306, 634333431307⟩ ⟨1257471633394, 1257471633396⟩ mwBlock7_prefix_1 mwChunk_3600

private theorem mwBlock7_prefix_3 : mertensWeightedBlockEval 3584 48 = some ⟨3764682407278, 3764682407284⟩ := by
  exact @weightedBlock_append 3584 32 16 ⟨1891805064700, 1891805064703⟩ ⟨1872877342578, 1872877342581⟩ mwBlock7_prefix_2 mwChunk_3616

private theorem mwBlock7_prefix_4 : mertensWeightedBlockEval 3584 64 = some ⟨5002758617124, 5002758617132⟩ := by
  exact @weightedBlock_append 3584 48 16 ⟨3764682407278, 3764682407284⟩ ⟨1238076209846, 1238076209848⟩ mwBlock7_prefix_3 mwChunk_3632

private theorem mwBlock7_prefix_5 : mertensWeightedBlockEval 3584 80 = some ⟨5615771458653, 5615771458662⟩ := by
  exact @weightedBlock_append 3584 64 16 ⟨5002758617124, 5002758617132⟩ ⟨613012841529, 613012841530⟩ mwBlock7_prefix_4 mwChunk_3648

private theorem mwBlock7_prefix_6 : mertensWeightedBlockEval 3584 96 = some ⟨7441044786234, 7441044786246⟩ := by
  exact @weightedBlock_append 3584 80 16 ⟨5615771458653, 5615771458662⟩ ⟨1825273327581, 1825273327584⟩ mwBlock7_prefix_5 mwChunk_3664

private theorem mwBlock7_prefix_7 : mertensWeightedBlockEval 3584 112 = some ⟨8044112286028, 8044112286041⟩ := by
  exact @weightedBlock_append 3584 96 16 ⟨7441044786234, 7441044786246⟩ ⟨603067499794, 603067499795⟩ mwBlock7_prefix_6 mwChunk_3680

private theorem mwBlock7_prefix_8 : mertensWeightedBlockEval 3584 128 = some ⟨9842933805057, 9842933805073⟩ := by
  exact @weightedBlock_append 3584 112 16 ⟨8044112286028, 8044112286041⟩ ⟨1798821519029, 1798821519032⟩ mwBlock7_prefix_7 mwChunk_3696

private theorem mwBlock7_prefix_9 : mertensWeightedBlockEval 3584 144 = some ⟨11029670776860, 11029670776878⟩ := by
  exact @weightedBlock_append 3584 128 16 ⟨9842933805057, 9842933805073⟩ ⟨1186736971803, 1186736971805⟩ mwBlock7_prefix_8 mwChunk_3712

private theorem mwBlock7_prefix_10 : mertensWeightedBlockEval 3584 160 = some ⟨12208660125188, 12208660125208⟩ := by
  exact @weightedBlock_append 3584 144 16 ⟨11029670776860, 11029670776878⟩ ⟨1178989348328, 1178989348330⟩ mwBlock7_prefix_9 mwChunk_3728

private theorem mwBlock7_prefix_11 : mertensWeightedBlockEval 3584 176 = some ⟨12208660125188, 12208660125208⟩ := by
  exact @weightedBlock_append 3584 160 16 ⟨12208660125188, 12208660125208⟩ ⟨0, 0⟩ mwBlock7_prefix_10 mwChunk_3744

private theorem mwBlock7_prefix_12 : mertensWeightedBlockEval 3584 192 = some ⟨13951059881222, 13951059881245⟩ := by
  exact @weightedBlock_append 3584 176 16 ⟨12208660125188, 12208660125208⟩ ⟨1742399756034, 1742399756037⟩ mwBlock7_prefix_11 mwChunk_3760

private theorem mwBlock7_prefix_13 : mertensWeightedBlockEval 3584 208 = some ⟨14528014348699, 14528014348723⟩ := by
  exact @weightedBlock_append 3584 192 16 ⟨13951059881222, 13951059881245⟩ ⟨576954467477, 576954467478⟩ mwBlock7_prefix_12 mwChunk_3776

private theorem mwBlock7_prefix_14 : mertensWeightedBlockEval 3584 224 = some ⟨16242932562883, 16242932562910⟩ := by
  exact @weightedBlock_append 3584 208 16 ⟨14528014348699, 14528014348723⟩ ⟨1714918214184, 1714918214187⟩ mwBlock7_prefix_13 mwChunk_3792

private theorem mwBlock7_prefix_15 : mertensWeightedBlockEval 3584 240 = some ⟨17372569455931, 17372569455960⟩ := by
  exact @weightedBlock_append 3584 224 16 ⟨16242932562883, 16242932562910⟩ ⟨1129636893048, 1129636893050⟩ mwBlock7_prefix_14 mwChunk_3808

private theorem mwBlock7_prefix_16 : mertensWeightedBlockEval 3584 256 = some ⟨17934345845221, 17934345845251⟩ := by
  exact @weightedBlock_append 3584 240 16 ⟨17372569455931, 17372569455960⟩ ⟨561776389290, 561776389291⟩ mwBlock7_prefix_15 mwChunk_3824

private theorem mwBlock7_prefix_17 : mertensWeightedBlockEval 3584 272 = some ⟨19605448427009, 19605448427042⟩ := by
  exact @weightedBlock_append 3584 256 16 ⟨17934345845221, 17934345845251⟩ ⟨1671102581788, 1671102581791⟩ mwBlock7_prefix_16 mwChunk_3840

private theorem mwBlock7_prefix_18 : mertensWeightedBlockEval 3584 288 = some ⟨20159054660781, 20159054660815⟩ := by
  exact @weightedBlock_append 3584 272 16 ⟨19605448427009, 19605448427042⟩ ⟨553606233772, 553606233773⟩ mwBlock7_prefix_17 mwChunk_3856

private theorem mwBlock7_prefix_19 : mertensWeightedBlockEval 3584 304 = some ⟨21257701118744, 21257701118780⟩ := by
  exact @weightedBlock_append 3584 288 16 ⟨20159054660781, 20159054660815⟩ ⟨1098646457963, 1098646457965⟩ mwBlock7_prefix_18 mwChunk_3872

private theorem mwBlock7_prefix_20 : mertensWeightedBlockEval 3584 320 = some ⟨21804372492561, 21804372492598⟩ := by
  exact @weightedBlock_append 3584 304 16 ⟨21257701118744, 21257701118780⟩ ⟨546671373817, 546671373818⟩ mwBlock7_prefix_19 mwChunk_3888

private theorem mwBlock7_prefix_21 : mertensWeightedBlockEval 3584 336 = some ⟨23965410514661, 23965410514702⟩ := by
  exact @weightedBlock_append 3584 320 16 ⟨21804372492561, 21804372492598⟩ ⟨2161038022100, 2161038022104⟩ mwBlock7_prefix_20 mwChunk_3904

private theorem mwBlock7_prefix_22 : mertensWeightedBlockEval 3584 352 = some ⟨25575216372154, 25575216372198⟩ := by
  exact @weightedBlock_append 3584 336 16 ⟨23965410514661, 23965410514702⟩ ⟨1609805857493, 1609805857496⟩ mwBlock7_prefix_21 mwChunk_3920

private theorem mwBlock7_prefix_23 : mertensWeightedBlockEval 3584 368 = some ⟨26639573644794, 26639573644840⟩ := by
  exact @weightedBlock_append 3584 352 16 ⟨25575216372154, 25575216372198⟩ ⟨1064357272640, 1064357272642⟩ mwBlock7_prefix_22 mwChunk_3936

private theorem mwBlock7_prefix_24 : mertensWeightedBlockEval 3584 384 = some ⟨27166218351452, 27166218351499⟩ := by
  exact @weightedBlock_append 3584 368 16 ⟨26639573644794, 26639573644840⟩ ⟨526644706658, 526644706659⟩ mwBlock7_prefix_23 mwChunk_3952

private theorem mwBlock7_prefix_25 : mertensWeightedBlockEval 3584 400 = some ⟨27166218351452, 27166218351499⟩ := by
  exact @weightedBlock_append 3584 384 16 ⟨27166218351452, 27166218351499⟩ ⟨0, 0⟩ mwBlock7_prefix_24 mwChunk_3968

private theorem mwBlock7_prefix_26 : mertensWeightedBlockEval 3584 416 = some ⟨27687416934158, 27687416934206⟩ := by
  exact @weightedBlock_append 3584 400 16 ⟨27166218351452, 27166218351499⟩ ⟨521198582706, 521198582707⟩ mwBlock7_prefix_25 mwChunk_3984

private theorem mwBlock7_prefix_27 : mertensWeightedBlockEval 3584 432 = some ⟨29755619947267, 29755619947319⟩ := by
  exact @weightedBlock_append 3584 416 16 ⟨27687416934158, 27687416934206⟩ ⟨2068203013109, 2068203013113⟩ mwBlock7_prefix_26 mwChunk_4000

private theorem mwBlock7_prefix_28 : mertensWeightedBlockEval 3584 448 = some ⟨31294951014744, 31294951014799⟩ := by
  exact @weightedBlock_append 3584 432 16 ⟨29755619947267, 29755619947319⟩ ⟨1539331067477, 1539331067480⟩ mwBlock7_prefix_27 mwChunk_4016

private theorem mwBlock7_prefix_29 : mertensWeightedBlockEval 3584 464 = some ⟨31294951014744, 31294951014799⟩ := by
  exact @weightedBlock_append 3584 448 16 ⟨31294951014744, 31294951014799⟩ ⟨0, 0⟩ mwBlock7_prefix_28 mwChunk_4032

private theorem mwBlock7_prefix_30 : mertensWeightedBlockEval 3584 480 = some ⟨32812929675920, 32812929675978⟩ := by
  exact @weightedBlock_append 3584 464 16 ⟨31294951014744, 31294951014799⟩ ⟨1517978661176, 1517978661179⟩ mwBlock7_prefix_29 mwChunk_4048

private theorem mwBlock7_prefix_31 : mertensWeightedBlockEval 3584 496 = some ⟨33813897008617, 33813897008677⟩ := by
  exact @weightedBlock_append 3584 480 16 ⟨32812929675920, 32812929675978⟩ ⟨1000967332697, 1000967332699⟩ mwBlock7_prefix_30 mwChunk_4064

private theorem mwBlock7_prefix_32 : mertensWeightedBlockEval 3584 512 = some ⟨34807517755895, 34807517755957⟩ := by
  exact @weightedBlock_append 3584 496 16 ⟨33813897008617, 33813897008677⟩ ⟨993620747278, 993620747280⟩ mwBlock7_prefix_31 mwChunk_4080

theorem mwBlock7_checked : mertensWeightedBlockEval 3584 512 = some mwBlock7 := mwBlock7_prefix_32

end JacobsthalFormal
