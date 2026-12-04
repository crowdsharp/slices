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


private theorem mwChunk_2048 : mertensWeightedBlockEval 2048 16 = some ⟨3604563585500, 3604563585502⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2064 : mertensWeightedBlockEval 2064 16 = some ⟨1784381927408, 1784381927409⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2080 : mertensWeightedBlockEval 2080 16 = some ⟨7035511996005, 7035511996009⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2096 : mertensWeightedBlockEval 2096 16 = some ⟨3455576994006, 3455576994008⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2112 : mertensWeightedBlockEval 2112 16 = some ⟨1715539808046, 1715539808047⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2128 : mertensWeightedBlockEval 2128 16 = some ⟨8404469989354, 8404469989359⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2144 : mertensWeightedBlockEval 2144 16 = some ⟨1656419912339, 1656419912340⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2160 : mertensWeightedBlockEval 2160 16 = some ⟨1644970254791, 1644970254792⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2176 : mertensWeightedBlockEval 2176 16 = some ⟨1619647038819, 1619647038820⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2192 : mertensWeightedBlockEval 2192 16 = some ⟨3168224230558, 3168224230560⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2208 : mertensWeightedBlockEval 2208 16 = some ⟨3136241831431, 3136241831433⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2224 : mertensWeightedBlockEval 2224 16 = some ⟨3081388929194, 3081388929196⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2240 : mertensWeightedBlockEval 2240 16 = some ⟨3058363659257, 3058363659259⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2256 : mertensWeightedBlockEval 2256 16 = some ⟨3005571732408, 3005571732410⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2272 : mertensWeightedBlockEval 2272 16 = some ⟨4462914868258, 4462914868261⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2288 : mertensWeightedBlockEval 2288 16 = some ⟨2939753363253, 2939753363255⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2304 : mertensWeightedBlockEval 2304 16 = some ⟨2904128843137, 2904128843139⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2320 : mertensWeightedBlockEval 2320 16 = some ⟨1425389293304, 1425389293305⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2336 : mertensWeightedBlockEval 2336 16 = some ⟨5649391513846, 5649391513850⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2352 : mertensWeightedBlockEval 2352 16 = some ⟨1398346165151, 1398346165152⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2368 : mertensWeightedBlockEval 2368 16 = some ⟨5501342260117, 5501342260121⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2384 : mertensWeightedBlockEval 2384 16 = some ⟨4075593643976, 4075593643979⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2400 : mertensWeightedBlockEval 2400 16 = some ⟨1340294892906, 1340294892907⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2416 : mertensWeightedBlockEval 2416 16 = some ⟨2661968408866, 2661968408868⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2432 : mertensWeightedBlockEval 2432 16 = some ⟨3926888707013, 3926888707016⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2448 : mertensWeightedBlockEval 2448 16 = some ⟨1291731184297, 1291731184298⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2464 : mertensWeightedBlockEval 2464 16 = some ⟨3836183467744, 3836183467747⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2480 : mertensWeightedBlockEval 2480 16 = some ⟨0, 0⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2496 : mertensWeightedBlockEval 2496 16 = some ⟨1249538969133, 1249538969134⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2512 : mertensWeightedBlockEval 2512 16 = some ⟨1232883607410, 1232883607411⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2528 : mertensWeightedBlockEval 2528 16 = some ⟨3653326316234, 3653326316237⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2544 : mertensWeightedBlockEval 2544 16 = some ⟨3614086687271, 3614086687274⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwBlock4_prefix_1 : mertensWeightedBlockEval 2048 16 = some ⟨3604563585500, 3604563585502⟩ := by
  exact mwChunk_2048

private theorem mwBlock4_prefix_2 : mertensWeightedBlockEval 2048 32 = some ⟨5388945512908, 5388945512911⟩ := by
  exact @weightedBlock_append 2048 16 16 ⟨3604563585500, 3604563585502⟩ ⟨1784381927408, 1784381927409⟩ mwBlock4_prefix_1 mwChunk_2064

private theorem mwBlock4_prefix_3 : mertensWeightedBlockEval 2048 48 = some ⟨12424457508913, 12424457508920⟩ := by
  exact @weightedBlock_append 2048 32 16 ⟨5388945512908, 5388945512911⟩ ⟨7035511996005, 7035511996009⟩ mwBlock4_prefix_2 mwChunk_2080

private theorem mwBlock4_prefix_4 : mertensWeightedBlockEval 2048 64 = some ⟨15880034502919, 15880034502928⟩ := by
  exact @weightedBlock_append 2048 48 16 ⟨12424457508913, 12424457508920⟩ ⟨3455576994006, 3455576994008⟩ mwBlock4_prefix_3 mwChunk_2096

private theorem mwBlock4_prefix_5 : mertensWeightedBlockEval 2048 80 = some ⟨17595574310965, 17595574310975⟩ := by
  exact @weightedBlock_append 2048 64 16 ⟨15880034502919, 15880034502928⟩ ⟨1715539808046, 1715539808047⟩ mwBlock4_prefix_4 mwChunk_2112

private theorem mwBlock4_prefix_6 : mertensWeightedBlockEval 2048 96 = some ⟨26000044300319, 26000044300334⟩ := by
  exact @weightedBlock_append 2048 80 16 ⟨17595574310965, 17595574310975⟩ ⟨8404469989354, 8404469989359⟩ mwBlock4_prefix_5 mwChunk_2128

private theorem mwBlock4_prefix_7 : mertensWeightedBlockEval 2048 112 = some ⟨27656464212658, 27656464212674⟩ := by
  exact @weightedBlock_append 2048 96 16 ⟨26000044300319, 26000044300334⟩ ⟨1656419912339, 1656419912340⟩ mwBlock4_prefix_6 mwChunk_2144

private theorem mwBlock4_prefix_8 : mertensWeightedBlockEval 2048 128 = some ⟨29301434467449, 29301434467466⟩ := by
  exact @weightedBlock_append 2048 112 16 ⟨27656464212658, 27656464212674⟩ ⟨1644970254791, 1644970254792⟩ mwBlock4_prefix_7 mwChunk_2160

private theorem mwBlock4_prefix_9 : mertensWeightedBlockEval 2048 144 = some ⟨30921081506268, 30921081506286⟩ := by
  exact @weightedBlock_append 2048 128 16 ⟨29301434467449, 29301434467466⟩ ⟨1619647038819, 1619647038820⟩ mwBlock4_prefix_8 mwChunk_2176

private theorem mwBlock4_prefix_10 : mertensWeightedBlockEval 2048 160 = some ⟨34089305736826, 34089305736846⟩ := by
  exact @weightedBlock_append 2048 144 16 ⟨30921081506268, 30921081506286⟩ ⟨3168224230558, 3168224230560⟩ mwBlock4_prefix_9 mwChunk_2192

private theorem mwBlock4_prefix_11 : mertensWeightedBlockEval 2048 176 = some ⟨37225547568257, 37225547568279⟩ := by
  exact @weightedBlock_append 2048 160 16 ⟨34089305736826, 34089305736846⟩ ⟨3136241831431, 3136241831433⟩ mwBlock4_prefix_10 mwChunk_2208

private theorem mwBlock4_prefix_12 : mertensWeightedBlockEval 2048 192 = some ⟨40306936497451, 40306936497475⟩ := by
  exact @weightedBlock_append 2048 176 16 ⟨37225547568257, 37225547568279⟩ ⟨3081388929194, 3081388929196⟩ mwBlock4_prefix_11 mwChunk_2224

private theorem mwBlock4_prefix_13 : mertensWeightedBlockEval 2048 208 = some ⟨43365300156708, 43365300156734⟩ := by
  exact @weightedBlock_append 2048 192 16 ⟨40306936497451, 40306936497475⟩ ⟨3058363659257, 3058363659259⟩ mwBlock4_prefix_12 mwChunk_2240

private theorem mwBlock4_prefix_14 : mertensWeightedBlockEval 2048 224 = some ⟨46370871889116, 46370871889144⟩ := by
  exact @weightedBlock_append 2048 208 16 ⟨43365300156708, 43365300156734⟩ ⟨3005571732408, 3005571732410⟩ mwBlock4_prefix_13 mwChunk_2256

private theorem mwBlock4_prefix_15 : mertensWeightedBlockEval 2048 240 = some ⟨50833786757374, 50833786757405⟩ := by
  exact @weightedBlock_append 2048 224 16 ⟨46370871889116, 46370871889144⟩ ⟨4462914868258, 4462914868261⟩ mwBlock4_prefix_14 mwChunk_2272

private theorem mwBlock4_prefix_16 : mertensWeightedBlockEval 2048 256 = some ⟨53773540120627, 53773540120660⟩ := by
  exact @weightedBlock_append 2048 240 16 ⟨50833786757374, 50833786757405⟩ ⟨2939753363253, 2939753363255⟩ mwBlock4_prefix_15 mwChunk_2288

private theorem mwBlock4_prefix_17 : mertensWeightedBlockEval 2048 272 = some ⟨56677668963764, 56677668963799⟩ := by
  exact @weightedBlock_append 2048 256 16 ⟨53773540120627, 53773540120660⟩ ⟨2904128843137, 2904128843139⟩ mwBlock4_prefix_16 mwChunk_2304

private theorem mwBlock4_prefix_18 : mertensWeightedBlockEval 2048 288 = some ⟨58103058257068, 58103058257104⟩ := by
  exact @weightedBlock_append 2048 272 16 ⟨56677668963764, 56677668963799⟩ ⟨1425389293304, 1425389293305⟩ mwBlock4_prefix_17 mwChunk_2320

private theorem mwBlock4_prefix_19 : mertensWeightedBlockEval 2048 304 = some ⟨63752449770914, 63752449770954⟩ := by
  exact @weightedBlock_append 2048 288 16 ⟨58103058257068, 58103058257104⟩ ⟨5649391513846, 5649391513850⟩ mwBlock4_prefix_18 mwChunk_2336

private theorem mwBlock4_prefix_20 : mertensWeightedBlockEval 2048 320 = some ⟨65150795936065, 65150795936106⟩ := by
  exact @weightedBlock_append 2048 304 16 ⟨63752449770914, 63752449770954⟩ ⟨1398346165151, 1398346165152⟩ mwBlock4_prefix_19 mwChunk_2352

private theorem mwBlock4_prefix_21 : mertensWeightedBlockEval 2048 336 = some ⟨70652138196182, 70652138196227⟩ := by
  exact @weightedBlock_append 2048 320 16 ⟨65150795936065, 65150795936106⟩ ⟨5501342260117, 5501342260121⟩ mwBlock4_prefix_20 mwChunk_2368

private theorem mwBlock4_prefix_22 : mertensWeightedBlockEval 2048 352 = some ⟨74727731840158, 74727731840206⟩ := by
  exact @weightedBlock_append 2048 336 16 ⟨70652138196182, 70652138196227⟩ ⟨4075593643976, 4075593643979⟩ mwBlock4_prefix_21 mwChunk_2384

private theorem mwBlock4_prefix_23 : mertensWeightedBlockEval 2048 368 = some ⟨76068026733064, 76068026733113⟩ := by
  exact @weightedBlock_append 2048 352 16 ⟨74727731840158, 74727731840206⟩ ⟨1340294892906, 1340294892907⟩ mwBlock4_prefix_22 mwChunk_2400

private theorem mwBlock4_prefix_24 : mertensWeightedBlockEval 2048 384 = some ⟨78729995141930, 78729995141981⟩ := by
  exact @weightedBlock_append 2048 368 16 ⟨76068026733064, 76068026733113⟩ ⟨2661968408866, 2661968408868⟩ mwBlock4_prefix_23 mwChunk_2416

private theorem mwBlock4_prefix_25 : mertensWeightedBlockEval 2048 400 = some ⟨82656883848943, 82656883848997⟩ := by
  exact @weightedBlock_append 2048 384 16 ⟨78729995141930, 78729995141981⟩ ⟨3926888707013, 3926888707016⟩ mwBlock4_prefix_24 mwChunk_2432

private theorem mwBlock4_prefix_26 : mertensWeightedBlockEval 2048 416 = some ⟨83948615033240, 83948615033295⟩ := by
  exact @weightedBlock_append 2048 400 16 ⟨82656883848943, 82656883848997⟩ ⟨1291731184297, 1291731184298⟩ mwBlock4_prefix_25 mwChunk_2448

private theorem mwBlock4_prefix_27 : mertensWeightedBlockEval 2048 432 = some ⟨87784798500984, 87784798501042⟩ := by
  exact @weightedBlock_append 2048 416 16 ⟨83948615033240, 83948615033295⟩ ⟨3836183467744, 3836183467747⟩ mwBlock4_prefix_26 mwChunk_2464

private theorem mwBlock4_prefix_28 : mertensWeightedBlockEval 2048 448 = some ⟨87784798500984, 87784798501042⟩ := by
  exact @weightedBlock_append 2048 432 16 ⟨87784798500984, 87784798501042⟩ ⟨0, 0⟩ mwBlock4_prefix_27 mwChunk_2480

private theorem mwBlock4_prefix_29 : mertensWeightedBlockEval 2048 464 = some ⟨89034337470117, 89034337470176⟩ := by
  exact @weightedBlock_append 2048 448 16 ⟨87784798500984, 87784798501042⟩ ⟨1249538969133, 1249538969134⟩ mwBlock4_prefix_28 mwChunk_2496

private theorem mwBlock4_prefix_30 : mertensWeightedBlockEval 2048 480 = some ⟨90267221077527, 90267221077587⟩ := by
  exact @weightedBlock_append 2048 464 16 ⟨89034337470117, 89034337470176⟩ ⟨1232883607410, 1232883607411⟩ mwBlock4_prefix_29 mwChunk_2512

private theorem mwBlock4_prefix_31 : mertensWeightedBlockEval 2048 496 = some ⟨93920547393761, 93920547393824⟩ := by
  exact @weightedBlock_append 2048 480 16 ⟨90267221077527, 90267221077587⟩ ⟨3653326316234, 3653326316237⟩ mwBlock4_prefix_30 mwChunk_2528

private theorem mwBlock4_prefix_32 : mertensWeightedBlockEval 2048 512 = some ⟨97534634081032, 97534634081098⟩ := by
  exact @weightedBlock_append 2048 496 16 ⟨93920547393761, 93920547393824⟩ ⟨3614086687271, 3614086687274⟩ mwBlock4_prefix_31 mwChunk_2544

theorem mwBlock4_checked : mertensWeightedBlockEval 2048 512 = some mwBlock4 := mwBlock4_prefix_32

end JacobsthalFormal
