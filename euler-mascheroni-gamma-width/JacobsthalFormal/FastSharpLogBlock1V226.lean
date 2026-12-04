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


private theorem mwChunk_512 :
    mertensWeightedBlockEval 512 16 = some ⟨46019130867143, 46019130867145⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_528 :
    mertensWeightedBlockEval 528 16 = some ⟨21542477164532, 21542477164533⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_544 :
    mertensWeightedBlockEval 544 16 = some ⟨41524631055039, 41524631055041⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_560 :
    mertensWeightedBlockEval 560 16 = some ⟨59147360894776, 59147360894779⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_576 :
    mertensWeightedBlockEval 576 16 = some ⟨37662863709214, 37662863709216⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_592 :
    mertensWeightedBlockEval 592 16 = some ⟨71208581923226, 71208581923230⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_608 :
    mertensWeightedBlockEval 608 16 = some ⟨50816528690937, 50816528690940⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_624 :
    mertensWeightedBlockEval 624 16 = some ⟨16218413358843, 16218413358844⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_640 :
    mertensWeightedBlockEval 640 16 = some ⟨62127326355685, 62127326355689⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_656 :
    mertensWeightedBlockEval 656 16 = some ⟨29853675783983, 29853675783985⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_672 :
    mertensWeightedBlockEval 672 16 = some ⟨42651092540539, 42651092540542⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_688 :
    mertensWeightedBlockEval 688 16 = some ⟨27066217983835, 27066217983837⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_704 :
    mertensWeightedBlockEval 704 16 = some ⟨25817956277062, 25817956277064⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_720 :
    mertensWeightedBlockEval 720 16 = some ⟨24779062327782, 24779062327784⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_736 :
    mertensWeightedBlockEval 736 16 = some ⟨35858011442408, 35858011442411⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_752 :
    mertensWeightedBlockEval 752 16 = some ⟨23055342018790, 23055342018792⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_768 :
    mertensWeightedBlockEval 768 16 = some ⟨22395626913860, 22395626913862⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_784 :
    mertensWeightedBlockEval 784 16 = some ⟨21310643767426, 21310643767428⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_800 :
    mertensWeightedBlockEval 800 16 = some ⟨20439991745123, 20439991745125⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_816 :
    mertensWeightedBlockEval 816 16 = some ⟨39515404529424, 39515404529428⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_832 :
    mertensWeightedBlockEval 832 16 = some ⟨9575285253309, 9575285253310⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_848 :
    mertensWeightedBlockEval 848 16 = some ⟨36746161220096, 36746161220100⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_864 :
    mertensWeightedBlockEval 864 16 = some ⟨8820682526530, 8820682526531⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_880 :
    mertensWeightedBlockEval 880 16 = some ⟨26093727114578, 26093727114581⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_896 :
    mertensWeightedBlockEval 896 16 = some ⟨16507543340725, 16507543340727⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_912 :
    mertensWeightedBlockEval 912 16 = some ⟨8087892876783, 8087892876784⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_928 :
    mertensWeightedBlockEval 928 16 = some ⟨23469943514414, 23469943514417⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_944 :
    mertensWeightedBlockEval 944 16 = some ⟨15210786725993, 15210786725995⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_960 :
    mertensWeightedBlockEval 960 16 = some ⟨14661834915394, 14661834915396⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_976 :
    mertensWeightedBlockEval 976 16 = some ⟨21389781203188, 21389781203191⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_992 :
    mertensWeightedBlockEval 992 16 = some ⟨6953340714877, 6953340714878⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1008 :
    mertensWeightedBlockEval 1008 16 = some ⟨26881669541615, 26881669541619⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwBlock1_prefix_1 :
    mertensWeightedBlockEval 512 16 = some ⟨46019130867143, 46019130867145⟩ := by
  exact mwChunk_512

private theorem mwBlock1_prefix_2 :
    mertensWeightedBlockEval 512 32 = some ⟨67561608031675, 67561608031678⟩ := by
  exact @weightedBlock_append 512 16 16 ⟨46019130867143, 46019130867145⟩ ⟨21542477164532, 21542477164533⟩ mwBlock1_prefix_1 mwChunk_528

private theorem mwBlock1_prefix_3 :
    mertensWeightedBlockEval 512 48 = some ⟨109086239086714, 109086239086719⟩ := by
  exact @weightedBlock_append 512 32 16 ⟨67561608031675, 67561608031678⟩ ⟨41524631055039, 41524631055041⟩ mwBlock1_prefix_2 mwChunk_544

private theorem mwBlock1_prefix_4 :
    mertensWeightedBlockEval 512 64 = some ⟨168233599981490, 168233599981498⟩ := by
  exact @weightedBlock_append 512 48 16 ⟨109086239086714, 109086239086719⟩ ⟨59147360894776, 59147360894779⟩ mwBlock1_prefix_3 mwChunk_560

private theorem mwBlock1_prefix_5 :
    mertensWeightedBlockEval 512 80 = some ⟨205896463690704, 205896463690714⟩ := by
  exact @weightedBlock_append 512 64 16 ⟨168233599981490, 168233599981498⟩ ⟨37662863709214, 37662863709216⟩ mwBlock1_prefix_4 mwChunk_576

private theorem mwBlock1_prefix_6 :
    mertensWeightedBlockEval 512 96 = some ⟨277105045613930, 277105045613944⟩ := by
  exact @weightedBlock_append 512 80 16 ⟨205896463690704, 205896463690714⟩ ⟨71208581923226, 71208581923230⟩ mwBlock1_prefix_5 mwChunk_592

private theorem mwBlock1_prefix_7 :
    mertensWeightedBlockEval 512 112 = some ⟨327921574304867, 327921574304884⟩ := by
  exact @weightedBlock_append 512 96 16 ⟨277105045613930, 277105045613944⟩ ⟨50816528690937, 50816528690940⟩ mwBlock1_prefix_6 mwChunk_608

private theorem mwBlock1_prefix_8 :
    mertensWeightedBlockEval 512 128 = some ⟨344139987663710, 344139987663728⟩ := by
  exact @weightedBlock_append 512 112 16 ⟨327921574304867, 327921574304884⟩ ⟨16218413358843, 16218413358844⟩ mwBlock1_prefix_7 mwChunk_624

private theorem mwBlock1_prefix_9 :
    mertensWeightedBlockEval 512 144 = some ⟨406267314019395, 406267314019417⟩ := by
  exact @weightedBlock_append 512 128 16 ⟨344139987663710, 344139987663728⟩ ⟨62127326355685, 62127326355689⟩ mwBlock1_prefix_8 mwChunk_640

private theorem mwBlock1_prefix_10 :
    mertensWeightedBlockEval 512 160 = some ⟨436120989803378, 436120989803402⟩ := by
  exact @weightedBlock_append 512 144 16 ⟨406267314019395, 406267314019417⟩ ⟨29853675783983, 29853675783985⟩ mwBlock1_prefix_9 mwChunk_656

private theorem mwBlock1_prefix_11 :
    mertensWeightedBlockEval 512 176 = some ⟨478772082343917, 478772082343944⟩ := by
  exact @weightedBlock_append 512 160 16 ⟨436120989803378, 436120989803402⟩ ⟨42651092540539, 42651092540542⟩ mwBlock1_prefix_10 mwChunk_672

private theorem mwBlock1_prefix_12 :
    mertensWeightedBlockEval 512 192 = some ⟨505838300327752, 505838300327781⟩ := by
  exact @weightedBlock_append 512 176 16 ⟨478772082343917, 478772082343944⟩ ⟨27066217983835, 27066217983837⟩ mwBlock1_prefix_11 mwChunk_688

private theorem mwBlock1_prefix_13 :
    mertensWeightedBlockEval 512 208 = some ⟨531656256604814, 531656256604845⟩ := by
  exact @weightedBlock_append 512 192 16 ⟨505838300327752, 505838300327781⟩ ⟨25817956277062, 25817956277064⟩ mwBlock1_prefix_12 mwChunk_704

private theorem mwBlock1_prefix_14 :
    mertensWeightedBlockEval 512 224 = some ⟨556435318932596, 556435318932629⟩ := by
  exact @weightedBlock_append 512 208 16 ⟨531656256604814, 531656256604845⟩ ⟨24779062327782, 24779062327784⟩ mwBlock1_prefix_13 mwChunk_720

private theorem mwBlock1_prefix_15 :
    mertensWeightedBlockEval 512 240 = some ⟨592293330375004, 592293330375040⟩ := by
  exact @weightedBlock_append 512 224 16 ⟨556435318932596, 556435318932629⟩ ⟨35858011442408, 35858011442411⟩ mwBlock1_prefix_14 mwChunk_736

private theorem mwBlock1_prefix_16 :
    mertensWeightedBlockEval 512 256 = some ⟨615348672393794, 615348672393832⟩ := by
  exact @weightedBlock_append 512 240 16 ⟨592293330375004, 592293330375040⟩ ⟨23055342018790, 23055342018792⟩ mwBlock1_prefix_15 mwChunk_752

private theorem mwBlock1_prefix_17 :
    mertensWeightedBlockEval 512 272 = some ⟨637744299307654, 637744299307694⟩ := by
  exact @weightedBlock_append 512 256 16 ⟨615348672393794, 615348672393832⟩ ⟨22395626913860, 22395626913862⟩ mwBlock1_prefix_16 mwChunk_768

private theorem mwBlock1_prefix_18 :
    mertensWeightedBlockEval 512 288 = some ⟨659054943075080, 659054943075122⟩ := by
  exact @weightedBlock_append 512 272 16 ⟨637744299307654, 637744299307694⟩ ⟨21310643767426, 21310643767428⟩ mwBlock1_prefix_17 mwChunk_784

private theorem mwBlock1_prefix_19 :
    mertensWeightedBlockEval 512 304 = some ⟨679494934820203, 679494934820247⟩ := by
  exact @weightedBlock_append 512 288 16 ⟨659054943075080, 659054943075122⟩ ⟨20439991745123, 20439991745125⟩ mwBlock1_prefix_18 mwChunk_800

private theorem mwBlock1_prefix_20 :
    mertensWeightedBlockEval 512 320 = some ⟨719010339349627, 719010339349675⟩ := by
  exact @weightedBlock_append 512 304 16 ⟨679494934820203, 679494934820247⟩ ⟨39515404529424, 39515404529428⟩ mwBlock1_prefix_19 mwChunk_816

private theorem mwBlock1_prefix_21 :
    mertensWeightedBlockEval 512 336 = some ⟨728585624602936, 728585624602985⟩ := by
  exact @weightedBlock_append 512 320 16 ⟨719010339349627, 719010339349675⟩ ⟨9575285253309, 9575285253310⟩ mwBlock1_prefix_20 mwChunk_832

private theorem mwBlock1_prefix_22 :
    mertensWeightedBlockEval 512 352 = some ⟨765331785823032, 765331785823085⟩ := by
  exact @weightedBlock_append 512 336 16 ⟨728585624602936, 728585624602985⟩ ⟨36746161220096, 36746161220100⟩ mwBlock1_prefix_21 mwChunk_848

private theorem mwBlock1_prefix_23 :
    mertensWeightedBlockEval 512 368 = some ⟨774152468349562, 774152468349616⟩ := by
  exact @weightedBlock_append 512 352 16 ⟨765331785823032, 765331785823085⟩ ⟨8820682526530, 8820682526531⟩ mwBlock1_prefix_22 mwChunk_864

private theorem mwBlock1_prefix_24 :
    mertensWeightedBlockEval 512 384 = some ⟨800246195464140, 800246195464197⟩ := by
  exact @weightedBlock_append 512 368 16 ⟨774152468349562, 774152468349616⟩ ⟨26093727114578, 26093727114581⟩ mwBlock1_prefix_23 mwChunk_880

private theorem mwBlock1_prefix_25 :
    mertensWeightedBlockEval 512 400 = some ⟨816753738804865, 816753738804924⟩ := by
  exact @weightedBlock_append 512 384 16 ⟨800246195464140, 800246195464197⟩ ⟨16507543340725, 16507543340727⟩ mwBlock1_prefix_24 mwChunk_896

private theorem mwBlock1_prefix_26 :
    mertensWeightedBlockEval 512 416 = some ⟨824841631681648, 824841631681708⟩ := by
  exact @weightedBlock_append 512 400 16 ⟨816753738804865, 816753738804924⟩ ⟨8087892876783, 8087892876784⟩ mwBlock1_prefix_25 mwChunk_912

private theorem mwBlock1_prefix_27 :
    mertensWeightedBlockEval 512 432 = some ⟨848311575196062, 848311575196125⟩ := by
  exact @weightedBlock_append 512 416 16 ⟨824841631681648, 824841631681708⟩ ⟨23469943514414, 23469943514417⟩ mwBlock1_prefix_26 mwChunk_928

private theorem mwBlock1_prefix_28 :
    mertensWeightedBlockEval 512 448 = some ⟨863522361922055, 863522361922120⟩ := by
  exact @weightedBlock_append 512 432 16 ⟨848311575196062, 848311575196125⟩ ⟨15210786725993, 15210786725995⟩ mwBlock1_prefix_27 mwChunk_944

private theorem mwBlock1_prefix_29 :
    mertensWeightedBlockEval 512 464 = some ⟨878184196837449, 878184196837516⟩ := by
  exact @weightedBlock_append 512 448 16 ⟨863522361922055, 863522361922120⟩ ⟨14661834915394, 14661834915396⟩ mwBlock1_prefix_28 mwChunk_960

private theorem mwBlock1_prefix_30 :
    mertensWeightedBlockEval 512 480 = some ⟨899573978040637, 899573978040707⟩ := by
  exact @weightedBlock_append 512 464 16 ⟨878184196837449, 878184196837516⟩ ⟨21389781203188, 21389781203191⟩ mwBlock1_prefix_29 mwChunk_976

private theorem mwBlock1_prefix_31 :
    mertensWeightedBlockEval 512 496 = some ⟨906527318755514, 906527318755585⟩ := by
  exact @weightedBlock_append 512 480 16 ⟨899573978040637, 899573978040707⟩ ⟨6953340714877, 6953340714878⟩ mwBlock1_prefix_30 mwChunk_992

private theorem mwBlock1_prefix_32 :
    mertensWeightedBlockEval 512 512 = some ⟨933408988297129, 933408988297204⟩ := by
  exact @weightedBlock_append 512 496 16 ⟨906527318755514, 906527318755585⟩ ⟨26881669541615, 26881669541619⟩ mwBlock1_prefix_31 mwChunk_1008

theorem mwBlock1_checked : mertensWeightedBlockEval 512 512 = some mwBlock1 :=
  mwBlock1_prefix_32

end JacobsthalFormal
