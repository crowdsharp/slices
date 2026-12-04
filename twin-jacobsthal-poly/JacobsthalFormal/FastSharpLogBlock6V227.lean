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


private theorem mwChunk_3072 : mertensWeightedBlockEval 3072 16 = some ⟨1693036626498, 1693036626500⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3088 : mertensWeightedBlockEval 3088 16 = some ⟨842409499707, 842409499708⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3104 : mertensWeightedBlockEval 3104 16 = some ⟨1659545502827, 1659545502829⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3120 : mertensWeightedBlockEval 3120 16 = some ⟨826279046643, 826279046644⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3136 : mertensWeightedBlockEval 3136 16 = some ⟨818390259789, 818390259790⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3152 : mertensWeightedBlockEval 3152 16 = some ⟨1609720132390, 1609720132392⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3168 : mertensWeightedBlockEval 3168 16 = some ⟨1600234264508, 1600234264510⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3184 : mertensWeightedBlockEval 3184 16 = some ⟨1587064538026, 1587064538028⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3200 : mertensWeightedBlockEval 3200 16 = some ⟨1571312439048, 1571312439050⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3216 : mertensWeightedBlockEval 3216 16 = some ⟨2334609779465, 2334609779468⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3232 : mertensWeightedBlockEval 3232 16 = some ⟨0, 0⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3248 : mertensWeightedBlockEval 3248 16 = some ⟨3054434944488, 3054434944492⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3264 : mertensWeightedBlockEval 3264 16 = some ⟨756612042211, 756612042212⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3280 : mertensWeightedBlockEval 3280 16 = some ⟨0, 0⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3296 : mertensWeightedBlockEval 3296 16 = some ⟨2229590268314, 2229590268317⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3312 : mertensWeightedBlockEval 3312 16 = some ⟨2209458119878, 2209458119881⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3328 : mertensWeightedBlockEval 3328 16 = some ⟨2189610931354, 2189610931357⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3344 : mertensWeightedBlockEval 3344 16 = some ⟨1444522794775, 1444522794777⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3360 : mertensWeightedBlockEval 3360 16 = some ⟨2148301245190, 2148301245193⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3376 : mertensWeightedBlockEval 3376 16 = some ⟨1415056539052, 1415056539054⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3392 : mertensWeightedBlockEval 3392 16 = some ⟨700915011739, 700915011740⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3408 : mertensWeightedBlockEval 3408 16 = some ⟨698603517969, 698603517970⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3424 : mertensWeightedBlockEval 3424 16 = some ⟨690982099682, 690982099683⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3440 : mertensWeightedBlockEval 3440 16 = some ⟨684976076065, 684976076066⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3456 : mertensWeightedBlockEval 3456 16 = some ⟨3398206944163, 3398206944168⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3472 : mertensWeightedBlockEval 3472 16 = some ⟨0, 0⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3488 : mertensWeightedBlockEval 3488 16 = some ⟨1336297327315, 1336297327317⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3504 : mertensWeightedBlockEval 3504 16 = some ⟨1322760084650, 1322760084652⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3520 : mertensWeightedBlockEval 3520 16 = some ⟨1967633516932, 1967633516935⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3536 : mertensWeightedBlockEval 3536 16 = some ⟨1954443870930, 1954443870933⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3552 : mertensWeightedBlockEval 3552 16 = some ⟨1292206218873, 1292206218875⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3568 : mertensWeightedBlockEval 3568 16 = some ⟨1917686792910, 1917686792913⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwBlock6_prefix_1 : mertensWeightedBlockEval 3072 16 = some ⟨1693036626498, 1693036626500⟩ := by
  exact mwChunk_3072

private theorem mwBlock6_prefix_2 : mertensWeightedBlockEval 3072 32 = some ⟨2535446126205, 2535446126208⟩ := by
  exact @weightedBlock_append 3072 16 16 ⟨1693036626498, 1693036626500⟩ ⟨842409499707, 842409499708⟩ mwBlock6_prefix_1 mwChunk_3088

private theorem mwBlock6_prefix_3 : mertensWeightedBlockEval 3072 48 = some ⟨4194991629032, 4194991629037⟩ := by
  exact @weightedBlock_append 3072 32 16 ⟨2535446126205, 2535446126208⟩ ⟨1659545502827, 1659545502829⟩ mwBlock6_prefix_2 mwChunk_3104

private theorem mwBlock6_prefix_4 : mertensWeightedBlockEval 3072 64 = some ⟨5021270675675, 5021270675681⟩ := by
  exact @weightedBlock_append 3072 48 16 ⟨4194991629032, 4194991629037⟩ ⟨826279046643, 826279046644⟩ mwBlock6_prefix_3 mwChunk_3120

private theorem mwBlock6_prefix_5 : mertensWeightedBlockEval 3072 80 = some ⟨5839660935464, 5839660935471⟩ := by
  exact @weightedBlock_append 3072 64 16 ⟨5021270675675, 5021270675681⟩ ⟨818390259789, 818390259790⟩ mwBlock6_prefix_4 mwChunk_3136

private theorem mwBlock6_prefix_6 : mertensWeightedBlockEval 3072 96 = some ⟨7449381067854, 7449381067863⟩ := by
  exact @weightedBlock_append 3072 80 16 ⟨5839660935464, 5839660935471⟩ ⟨1609720132390, 1609720132392⟩ mwBlock6_prefix_5 mwChunk_3152

private theorem mwBlock6_prefix_7 : mertensWeightedBlockEval 3072 112 = some ⟨9049615332362, 9049615332373⟩ := by
  exact @weightedBlock_append 3072 96 16 ⟨7449381067854, 7449381067863⟩ ⟨1600234264508, 1600234264510⟩ mwBlock6_prefix_6 mwChunk_3168

private theorem mwBlock6_prefix_8 : mertensWeightedBlockEval 3072 128 = some ⟨10636679870388, 10636679870401⟩ := by
  exact @weightedBlock_append 3072 112 16 ⟨9049615332362, 9049615332373⟩ ⟨1587064538026, 1587064538028⟩ mwBlock6_prefix_7 mwChunk_3184

private theorem mwBlock6_prefix_9 : mertensWeightedBlockEval 3072 144 = some ⟨12207992309436, 12207992309451⟩ := by
  exact @weightedBlock_append 3072 128 16 ⟨10636679870388, 10636679870401⟩ ⟨1571312439048, 1571312439050⟩ mwBlock6_prefix_8 mwChunk_3200

private theorem mwBlock6_prefix_10 : mertensWeightedBlockEval 3072 160 = some ⟨14542602088901, 14542602088919⟩ := by
  exact @weightedBlock_append 3072 144 16 ⟨12207992309436, 12207992309451⟩ ⟨2334609779465, 2334609779468⟩ mwBlock6_prefix_9 mwChunk_3216

private theorem mwBlock6_prefix_11 : mertensWeightedBlockEval 3072 176 = some ⟨14542602088901, 14542602088919⟩ := by
  exact @weightedBlock_append 3072 160 16 ⟨14542602088901, 14542602088919⟩ ⟨0, 0⟩ mwBlock6_prefix_10 mwChunk_3232

private theorem mwBlock6_prefix_12 : mertensWeightedBlockEval 3072 192 = some ⟨17597037033389, 17597037033411⟩ := by
  exact @weightedBlock_append 3072 176 16 ⟨14542602088901, 14542602088919⟩ ⟨3054434944488, 3054434944492⟩ mwBlock6_prefix_11 mwChunk_3248

private theorem mwBlock6_prefix_13 : mertensWeightedBlockEval 3072 208 = some ⟨18353649075600, 18353649075623⟩ := by
  exact @weightedBlock_append 3072 192 16 ⟨17597037033389, 17597037033411⟩ ⟨756612042211, 756612042212⟩ mwBlock6_prefix_12 mwChunk_3264

private theorem mwBlock6_prefix_14 : mertensWeightedBlockEval 3072 224 = some ⟨18353649075600, 18353649075623⟩ := by
  exact @weightedBlock_append 3072 208 16 ⟨18353649075600, 18353649075623⟩ ⟨0, 0⟩ mwBlock6_prefix_13 mwChunk_3280

private theorem mwBlock6_prefix_15 : mertensWeightedBlockEval 3072 240 = some ⟨20583239343914, 20583239343940⟩ := by
  exact @weightedBlock_append 3072 224 16 ⟨18353649075600, 18353649075623⟩ ⟨2229590268314, 2229590268317⟩ mwBlock6_prefix_14 mwChunk_3296

private theorem mwBlock6_prefix_16 : mertensWeightedBlockEval 3072 256 = some ⟨22792697463792, 22792697463821⟩ := by
  exact @weightedBlock_append 3072 240 16 ⟨20583239343914, 20583239343940⟩ ⟨2209458119878, 2209458119881⟩ mwBlock6_prefix_15 mwChunk_3312

private theorem mwBlock6_prefix_17 : mertensWeightedBlockEval 3072 272 = some ⟨24982308395146, 24982308395178⟩ := by
  exact @weightedBlock_append 3072 256 16 ⟨22792697463792, 22792697463821⟩ ⟨2189610931354, 2189610931357⟩ mwBlock6_prefix_16 mwChunk_3328

private theorem mwBlock6_prefix_18 : mertensWeightedBlockEval 3072 288 = some ⟨26426831189921, 26426831189955⟩ := by
  exact @weightedBlock_append 3072 272 16 ⟨24982308395146, 24982308395178⟩ ⟨1444522794775, 1444522794777⟩ mwBlock6_prefix_17 mwChunk_3344

private theorem mwBlock6_prefix_19 : mertensWeightedBlockEval 3072 304 = some ⟨28575132435111, 28575132435148⟩ := by
  exact @weightedBlock_append 3072 288 16 ⟨26426831189921, 26426831189955⟩ ⟨2148301245190, 2148301245193⟩ mwBlock6_prefix_18 mwChunk_3360

private theorem mwBlock6_prefix_20 : mertensWeightedBlockEval 3072 320 = some ⟨29990188974163, 29990188974202⟩ := by
  exact @weightedBlock_append 3072 304 16 ⟨28575132435111, 28575132435148⟩ ⟨1415056539052, 1415056539054⟩ mwBlock6_prefix_19 mwChunk_3376

private theorem mwBlock6_prefix_21 : mertensWeightedBlockEval 3072 336 = some ⟨30691103985902, 30691103985942⟩ := by
  exact @weightedBlock_append 3072 320 16 ⟨29990188974163, 29990188974202⟩ ⟨700915011739, 700915011740⟩ mwBlock6_prefix_20 mwChunk_3392

private theorem mwBlock6_prefix_22 : mertensWeightedBlockEval 3072 352 = some ⟨31389707503871, 31389707503912⟩ := by
  exact @weightedBlock_append 3072 336 16 ⟨30691103985902, 30691103985942⟩ ⟨698603517969, 698603517970⟩ mwBlock6_prefix_21 mwChunk_3408

private theorem mwBlock6_prefix_23 : mertensWeightedBlockEval 3072 368 = some ⟨32080689603553, 32080689603595⟩ := by
  exact @weightedBlock_append 3072 352 16 ⟨31389707503871, 31389707503912⟩ ⟨690982099682, 690982099683⟩ mwBlock6_prefix_22 mwChunk_3424

private theorem mwBlock6_prefix_24 : mertensWeightedBlockEval 3072 384 = some ⟨32765665679618, 32765665679661⟩ := by
  exact @weightedBlock_append 3072 368 16 ⟨32080689603553, 32080689603595⟩ ⟨684976076065, 684976076066⟩ mwBlock6_prefix_23 mwChunk_3440

private theorem mwBlock6_prefix_25 : mertensWeightedBlockEval 3072 400 = some ⟨36163872623781, 36163872623829⟩ := by
  exact @weightedBlock_append 3072 384 16 ⟨32765665679618, 32765665679661⟩ ⟨3398206944163, 3398206944168⟩ mwBlock6_prefix_24 mwChunk_3456

private theorem mwBlock6_prefix_26 : mertensWeightedBlockEval 3072 416 = some ⟨36163872623781, 36163872623829⟩ := by
  exact @weightedBlock_append 3072 400 16 ⟨36163872623781, 36163872623829⟩ ⟨0, 0⟩ mwBlock6_prefix_25 mwChunk_3472

private theorem mwBlock6_prefix_27 : mertensWeightedBlockEval 3072 432 = some ⟨37500169951096, 37500169951146⟩ := by
  exact @weightedBlock_append 3072 416 16 ⟨36163872623781, 36163872623829⟩ ⟨1336297327315, 1336297327317⟩ mwBlock6_prefix_26 mwChunk_3488

private theorem mwBlock6_prefix_28 : mertensWeightedBlockEval 3072 448 = some ⟨38822930035746, 38822930035798⟩ := by
  exact @weightedBlock_append 3072 432 16 ⟨37500169951096, 37500169951146⟩ ⟨1322760084650, 1322760084652⟩ mwBlock6_prefix_27 mwChunk_3504

private theorem mwBlock6_prefix_29 : mertensWeightedBlockEval 3072 464 = some ⟨40790563552678, 40790563552733⟩ := by
  exact @weightedBlock_append 3072 448 16 ⟨38822930035746, 38822930035798⟩ ⟨1967633516932, 1967633516935⟩ mwBlock6_prefix_28 mwChunk_3520

private theorem mwBlock6_prefix_30 : mertensWeightedBlockEval 3072 480 = some ⟨42745007423608, 42745007423666⟩ := by
  exact @weightedBlock_append 3072 464 16 ⟨40790563552678, 40790563552733⟩ ⟨1954443870930, 1954443870933⟩ mwBlock6_prefix_29 mwChunk_3536

private theorem mwBlock6_prefix_31 : mertensWeightedBlockEval 3072 496 = some ⟨44037213642481, 44037213642541⟩ := by
  exact @weightedBlock_append 3072 480 16 ⟨42745007423608, 42745007423666⟩ ⟨1292206218873, 1292206218875⟩ mwBlock6_prefix_30 mwChunk_3552

private theorem mwBlock6_prefix_32 : mertensWeightedBlockEval 3072 512 = some ⟨45954900435391, 45954900435454⟩ := by
  exact @weightedBlock_append 3072 496 16 ⟨44037213642481, 44037213642541⟩ ⟨1917686792910, 1917686792913⟩ mwBlock6_prefix_31 mwChunk_3568

theorem mwBlock6_checked : mertensWeightedBlockEval 3072 512 = some mwBlock6 := mwBlock6_prefix_32

end JacobsthalFormal
