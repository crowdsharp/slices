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


private theorem mwChunk_1024 :
    mertensWeightedBlockEval 1024 16 = some ⟨19484387845338, 19484387845341⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1040 :
    mertensWeightedBlockEval 1040 16 = some ⟨12631643964161, 12631643964163⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1056 :
    mertensWeightedBlockEval 1056 16 = some ⟨18476729596236, 18476729596239⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1072 :
    mertensWeightedBlockEval 1072 16 = some ⟨5922307063658, 5922307063659⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1088 :
    mertensWeightedBlockEval 1088 16 = some ⟨23330151418687, 23330151418691⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1104 :
    mertensWeightedBlockEval 1104 16 = some ⟨11336032160594, 11336032160596⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1120 :
    mertensWeightedBlockEval 1120 16 = some ⟨11093836702815, 11093836702817⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1136 :
    mertensWeightedBlockEval 1136 16 = some ⟨5324962345576, 5324962345577⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1152 :
    mertensWeightedBlockEval 1152 16 = some ⟨10531073811695, 10531073811697⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1168 :
    mertensWeightedBlockEval 1168 16 = some ⟨10233337186295, 10233337186297⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1184 :
    mertensWeightedBlockEval 1184 16 = some ⟨10010287339633, 10010287339635⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1200 :
    mertensWeightedBlockEval 1200 16 = some ⟨9750141744356, 9750141744358⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1216 :
    mertensWeightedBlockEval 1216 16 = some ⟨18970451504470, 18970451504474⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1232 :
    mertensWeightedBlockEval 1232 16 = some ⟨4657136074326, 4657136074327⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1248 :
    mertensWeightedBlockEval 1248 16 = some ⟨9081101048320, 9081101048322⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1264 :
    mertensWeightedBlockEval 1264 16 = some ⟨8765976660327, 8765976660329⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1280 :
    mertensWeightedBlockEval 1280 16 = some ⟨12966071914630, 12966071914633⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1296 :
    mertensWeightedBlockEval 1296 16 = some ⟨16935578957741, 16935578957745⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1312 :
    mertensWeightedBlockEval 1312 16 = some ⟨12340490469354, 12340490469357⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1328 :
    mertensWeightedBlockEval 1328 16 = some ⟨0, 0⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1344 :
    mertensWeightedBlockEval 1344 16 = some ⟨0, 0⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1360 :
    mertensWeightedBlockEval 1360 16 = some ⟨11600495462032, 11600495462035⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1376 :
    mertensWeightedBlockEval 1376 16 = some ⟨3794017753050, 3794017753051⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1392 :
    mertensWeightedBlockEval 1392 16 = some ⟨3703602396697, 3703602396698⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1408 :
    mertensWeightedBlockEval 1408 16 = some ⟨7242880454097, 7242880454099⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1424 :
    mertensWeightedBlockEval 1424 16 = some ⟨14185151511934, 14185151511938⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1440 :
    mertensWeightedBlockEval 1440 16 = some ⟨10389461047766, 10389461047769⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1456 :
    mertensWeightedBlockEval 1456 16 = some ⟨6797903406284, 6797903406286⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1472 :
    mertensWeightedBlockEval 1472 16 = some ⟨9958699921208, 9958699921211⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1488 :
    mertensWeightedBlockEval 1488 16 = some ⟨9834919057668, 9834919057671⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1504 :
    mertensWeightedBlockEval 1504 16 = some ⟨3208491794072, 3208491794073⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_1520 :
    mertensWeightedBlockEval 1520 16 = some ⟨6292325009213, 6292325009215⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwBlock2_prefix_1 :
    mertensWeightedBlockEval 1024 16 = some ⟨19484387845338, 19484387845341⟩ := by
  exact mwChunk_1024

private theorem mwBlock2_prefix_2 :
    mertensWeightedBlockEval 1024 32 = some ⟨32116031809499, 32116031809504⟩ := by
  exact @weightedBlock_append 1024 16 16 ⟨19484387845338, 19484387845341⟩ ⟨12631643964161, 12631643964163⟩ mwBlock2_prefix_1 mwChunk_1040

private theorem mwBlock2_prefix_3 :
    mertensWeightedBlockEval 1024 48 = some ⟨50592761405735, 50592761405743⟩ := by
  exact @weightedBlock_append 1024 32 16 ⟨32116031809499, 32116031809504⟩ ⟨18476729596236, 18476729596239⟩ mwBlock2_prefix_2 mwChunk_1056

private theorem mwBlock2_prefix_4 :
    mertensWeightedBlockEval 1024 64 = some ⟨56515068469393, 56515068469402⟩ := by
  exact @weightedBlock_append 1024 48 16 ⟨50592761405735, 50592761405743⟩ ⟨5922307063658, 5922307063659⟩ mwBlock2_prefix_3 mwChunk_1072

private theorem mwBlock2_prefix_5 :
    mertensWeightedBlockEval 1024 80 = some ⟨79845219888080, 79845219888093⟩ := by
  exact @weightedBlock_append 1024 64 16 ⟨56515068469393, 56515068469402⟩ ⟨23330151418687, 23330151418691⟩ mwBlock2_prefix_4 mwChunk_1088

private theorem mwBlock2_prefix_6 :
    mertensWeightedBlockEval 1024 96 = some ⟨91181252048674, 91181252048689⟩ := by
  exact @weightedBlock_append 1024 80 16 ⟨79845219888080, 79845219888093⟩ ⟨11336032160594, 11336032160596⟩ mwBlock2_prefix_5 mwChunk_1104

private theorem mwBlock2_prefix_7 :
    mertensWeightedBlockEval 1024 112 = some ⟨102275088751489, 102275088751506⟩ := by
  exact @weightedBlock_append 1024 96 16 ⟨91181252048674, 91181252048689⟩ ⟨11093836702815, 11093836702817⟩ mwBlock2_prefix_6 mwChunk_1120

private theorem mwBlock2_prefix_8 :
    mertensWeightedBlockEval 1024 128 = some ⟨107600051097065, 107600051097083⟩ := by
  exact @weightedBlock_append 1024 112 16 ⟨102275088751489, 102275088751506⟩ ⟨5324962345576, 5324962345577⟩ mwBlock2_prefix_7 mwChunk_1136

private theorem mwBlock2_prefix_9 :
    mertensWeightedBlockEval 1024 144 = some ⟨118131124908760, 118131124908780⟩ := by
  exact @weightedBlock_append 1024 128 16 ⟨107600051097065, 107600051097083⟩ ⟨10531073811695, 10531073811697⟩ mwBlock2_prefix_8 mwChunk_1152

private theorem mwBlock2_prefix_10 :
    mertensWeightedBlockEval 1024 160 = some ⟨128364462095055, 128364462095077⟩ := by
  exact @weightedBlock_append 1024 144 16 ⟨118131124908760, 118131124908780⟩ ⟨10233337186295, 10233337186297⟩ mwBlock2_prefix_9 mwChunk_1168

private theorem mwBlock2_prefix_11 :
    mertensWeightedBlockEval 1024 176 = some ⟨138374749434688, 138374749434712⟩ := by
  exact @weightedBlock_append 1024 160 16 ⟨128364462095055, 128364462095077⟩ ⟨10010287339633, 10010287339635⟩ mwBlock2_prefix_10 mwChunk_1184

private theorem mwBlock2_prefix_12 :
    mertensWeightedBlockEval 1024 192 = some ⟨148124891179044, 148124891179070⟩ := by
  exact @weightedBlock_append 1024 176 16 ⟨138374749434688, 138374749434712⟩ ⟨9750141744356, 9750141744358⟩ mwBlock2_prefix_11 mwChunk_1200

private theorem mwBlock2_prefix_13 :
    mertensWeightedBlockEval 1024 208 = some ⟨167095342683514, 167095342683544⟩ := by
  exact @weightedBlock_append 1024 192 16 ⟨148124891179044, 148124891179070⟩ ⟨18970451504470, 18970451504474⟩ mwBlock2_prefix_12 mwChunk_1216

private theorem mwBlock2_prefix_14 :
    mertensWeightedBlockEval 1024 224 = some ⟨171752478757840, 171752478757871⟩ := by
  exact @weightedBlock_append 1024 208 16 ⟨167095342683514, 167095342683544⟩ ⟨4657136074326, 4657136074327⟩ mwBlock2_prefix_13 mwChunk_1232

private theorem mwBlock2_prefix_15 :
    mertensWeightedBlockEval 1024 240 = some ⟨180833579806160, 180833579806193⟩ := by
  exact @weightedBlock_append 1024 224 16 ⟨171752478757840, 171752478757871⟩ ⟨9081101048320, 9081101048322⟩ mwBlock2_prefix_14 mwChunk_1248

private theorem mwBlock2_prefix_16 :
    mertensWeightedBlockEval 1024 256 = some ⟨189599556466487, 189599556466522⟩ := by
  exact @weightedBlock_append 1024 240 16 ⟨180833579806160, 180833579806193⟩ ⟨8765976660327, 8765976660329⟩ mwBlock2_prefix_15 mwChunk_1264

private theorem mwBlock2_prefix_17 :
    mertensWeightedBlockEval 1024 272 = some ⟨202565628381117, 202565628381155⟩ := by
  exact @weightedBlock_append 1024 256 16 ⟨189599556466487, 189599556466522⟩ ⟨12966071914630, 12966071914633⟩ mwBlock2_prefix_16 mwChunk_1280

private theorem mwBlock2_prefix_18 :
    mertensWeightedBlockEval 1024 288 = some ⟨219501207338858, 219501207338900⟩ := by
  exact @weightedBlock_append 1024 272 16 ⟨202565628381117, 202565628381155⟩ ⟨16935578957741, 16935578957745⟩ mwBlock2_prefix_17 mwChunk_1296

private theorem mwBlock2_prefix_19 :
    mertensWeightedBlockEval 1024 304 = some ⟨231841697808212, 231841697808257⟩ := by
  exact @weightedBlock_append 1024 288 16 ⟨219501207338858, 219501207338900⟩ ⟨12340490469354, 12340490469357⟩ mwBlock2_prefix_18 mwChunk_1312

private theorem mwBlock2_prefix_20 :
    mertensWeightedBlockEval 1024 320 = some ⟨231841697808212, 231841697808257⟩ := by
  exact @weightedBlock_append 1024 304 16 ⟨231841697808212, 231841697808257⟩ ⟨0, 0⟩ mwBlock2_prefix_19 mwChunk_1328

private theorem mwBlock2_prefix_21 :
    mertensWeightedBlockEval 1024 336 = some ⟨231841697808212, 231841697808257⟩ := by
  exact @weightedBlock_append 1024 320 16 ⟨231841697808212, 231841697808257⟩ ⟨0, 0⟩ mwBlock2_prefix_20 mwChunk_1344

private theorem mwBlock2_prefix_22 :
    mertensWeightedBlockEval 1024 352 = some ⟨243442193270244, 243442193270292⟩ := by
  exact @weightedBlock_append 1024 336 16 ⟨231841697808212, 231841697808257⟩ ⟨11600495462032, 11600495462035⟩ mwBlock2_prefix_21 mwChunk_1360

private theorem mwBlock2_prefix_23 :
    mertensWeightedBlockEval 1024 368 = some ⟨247236211023294, 247236211023343⟩ := by
  exact @weightedBlock_append 1024 352 16 ⟨243442193270244, 243442193270292⟩ ⟨3794017753050, 3794017753051⟩ mwBlock2_prefix_22 mwChunk_1376

private theorem mwBlock2_prefix_24 :
    mertensWeightedBlockEval 1024 384 = some ⟨250939813419991, 250939813420041⟩ := by
  exact @weightedBlock_append 1024 368 16 ⟨247236211023294, 247236211023343⟩ ⟨3703602396697, 3703602396698⟩ mwBlock2_prefix_23 mwChunk_1392

private theorem mwBlock2_prefix_25 :
    mertensWeightedBlockEval 1024 400 = some ⟨258182693874088, 258182693874140⟩ := by
  exact @weightedBlock_append 1024 384 16 ⟨250939813419991, 250939813420041⟩ ⟨7242880454097, 7242880454099⟩ mwBlock2_prefix_24 mwChunk_1408

private theorem mwBlock2_prefix_26 :
    mertensWeightedBlockEval 1024 416 = some ⟨272367845386022, 272367845386078⟩ := by
  exact @weightedBlock_append 1024 400 16 ⟨258182693874088, 258182693874140⟩ ⟨14185151511934, 14185151511938⟩ mwBlock2_prefix_25 mwChunk_1424

private theorem mwBlock2_prefix_27 :
    mertensWeightedBlockEval 1024 432 = some ⟨282757306433788, 282757306433847⟩ := by
  exact @weightedBlock_append 1024 416 16 ⟨272367845386022, 272367845386078⟩ ⟨10389461047766, 10389461047769⟩ mwBlock2_prefix_26 mwChunk_1440

private theorem mwBlock2_prefix_28 :
    mertensWeightedBlockEval 1024 448 = some ⟨289555209840072, 289555209840133⟩ := by
  exact @weightedBlock_append 1024 432 16 ⟨282757306433788, 282757306433847⟩ ⟨6797903406284, 6797903406286⟩ mwBlock2_prefix_27 mwChunk_1456

private theorem mwBlock2_prefix_29 :
    mertensWeightedBlockEval 1024 464 = some ⟨299513909761280, 299513909761344⟩ := by
  exact @weightedBlock_append 1024 448 16 ⟨289555209840072, 289555209840133⟩ ⟨9958699921208, 9958699921211⟩ mwBlock2_prefix_28 mwChunk_1472

private theorem mwBlock2_prefix_30 :
    mertensWeightedBlockEval 1024 480 = some ⟨309348828818948, 309348828819015⟩ := by
  exact @weightedBlock_append 1024 464 16 ⟨299513909761280, 299513909761344⟩ ⟨9834919057668, 9834919057671⟩ mwBlock2_prefix_29 mwChunk_1488

private theorem mwBlock2_prefix_31 :
    mertensWeightedBlockEval 1024 496 = some ⟨312557320613020, 312557320613088⟩ := by
  exact @weightedBlock_append 1024 480 16 ⟨309348828818948, 309348828819015⟩ ⟨3208491794072, 3208491794073⟩ mwBlock2_prefix_30 mwChunk_1504

private theorem mwBlock2_prefix_32 :
    mertensWeightedBlockEval 1024 512 = some ⟨318849645622233, 318849645622303⟩ := by
  exact @weightedBlock_append 1024 496 16 ⟨312557320613020, 312557320613088⟩ ⟨6292325009213, 6292325009215⟩ mwBlock2_prefix_31 mwChunk_1520

theorem mwBlock2_checked : mertensWeightedBlockEval 1024 512 = some mwBlock2 :=
  mwBlock2_prefix_32

end JacobsthalFormal
