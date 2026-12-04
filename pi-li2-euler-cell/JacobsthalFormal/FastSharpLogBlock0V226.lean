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


private theorem mwChunk_0 :
    mertensWeightedBlockEval 0 16 = some ⟨694719759033337287, 694719759033337358⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_16 :
    mertensWeightedBlockEval 16 16 = some ⟨33061700520613809, 33061700520613817⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_32 :
    mertensWeightedBlockEval 32 16 = some ⟨8838712947606189, 8838712947606194⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_48 :
    mertensWeightedBlockEval 48 16 = some ⟨3755354556973701, 3755354556973704⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_64 :
    mertensWeightedBlockEval 64 16 = some ⟨3333932920967550, 3333932920967555⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_80 :
    mertensWeightedBlockEval 80 16 = some ⟨1222371588036164, 1222371588036166⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_96 :
    mertensWeightedBlockEval 96 16 = some ⟨2199874670934373, 2199874670934378⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_112 :
    mertensWeightedBlockEval 112 16 = some ⟨676253231271061, 676253231271063⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_128 :
    mertensWeightedBlockEval 128 16 = some ⟨807576952052079, 807576952052082⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_144 :
    mertensWeightedBlockEval 144 16 = some ⟨654874007410432, 654874007410435⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_160 :
    mertensWeightedBlockEval 160 16 = some ⟨550704690820463, 550704690820466⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_176 :
    mertensWeightedBlockEval 176 16 = some ⟨467099503598195, 467099503598198⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_192 :
    mertensWeightedBlockEval 192 16 = some ⟨413188965461455, 413188965461458⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_208 :
    mertensWeightedBlockEval 208 16 = some ⟨230004728345145, 230004728345147⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_224 :
    mertensWeightedBlockEval 224 16 = some ⟨406933958039373, 406933958039377⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_240 :
    mertensWeightedBlockEval 240 16 = some ⟨182882083168272, 182882083168274⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_256 :
    mertensWeightedBlockEval 256 16 = some ⟨319376957319720, 319376957319724⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_272 :
    mertensWeightedBlockEval 272 16 = some ⟨215964209492520, 215964209492523⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_288 :
    mertensWeightedBlockEval 288 16 = some ⟨66391283007820, 66391283007821⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_304 :
    mertensWeightedBlockEval 304 16 = some ⟨236828177174898, 236828177174902⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_320 :
    mertensWeightedBlockEval 320 16 = some ⟨53118359199643, 53118359199644⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_336 :
    mertensWeightedBlockEval 336 16 = some ⟨148327769680181, 148327769680184⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_352 :
    mertensWeightedBlockEval 352 16 = some ⟨136953746705750, 136953746705753⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_368 :
    mertensWeightedBlockEval 368 16 = some ⟨124776252431856, 124776252431859⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_384 :
    mertensWeightedBlockEval 384 16 = some ⟨77574543145386, 77574543145388⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_400 :
    mertensWeightedBlockEval 400 16 = some ⟨73406729081595, 73406729081597⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_416 :
    mertensWeightedBlockEval 416 16 = some ⟨101379455669109, 101379455669112⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_432 :
    mertensWeightedBlockEval 432 16 = some ⟨95218188346180, 95218188346183⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_448 :
    mertensWeightedBlockEval 448 16 = some ⟨117366951822353, 117366951822357⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_464 :
    mertensWeightedBlockEval 464 16 = some ⟨55198273496337, 55198273496339⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_480 :
    mertensWeightedBlockEval 480 16 = some ⟨51901103253243, 51901103253245⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_496 :
    mertensWeightedBlockEval 496 16 = some ⟨73738977865481, 73738977865484⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwBlock0_prefix_1 :
    mertensWeightedBlockEval 0 16 = some ⟨694719759033337287, 694719759033337358⟩ := by
  exact mwChunk_0

private theorem mwBlock0_prefix_2 :
    mertensWeightedBlockEval 0 32 = some ⟨727781459553951096, 727781459553951175⟩ := by
  exact @weightedBlock_append 0 16 16 ⟨694719759033337287, 694719759033337358⟩ ⟨33061700520613809, 33061700520613817⟩ mwBlock0_prefix_1 mwChunk_16

private theorem mwBlock0_prefix_3 :
    mertensWeightedBlockEval 0 48 = some ⟨736620172501557285, 736620172501557369⟩ := by
  exact @weightedBlock_append 0 32 16 ⟨727781459553951096, 727781459553951175⟩ ⟨8838712947606189, 8838712947606194⟩ mwBlock0_prefix_2 mwChunk_32

private theorem mwBlock0_prefix_4 :
    mertensWeightedBlockEval 0 64 = some ⟨740375527058530986, 740375527058531073⟩ := by
  exact @weightedBlock_append 0 48 16 ⟨736620172501557285, 736620172501557369⟩ ⟨3755354556973701, 3755354556973704⟩ mwBlock0_prefix_3 mwChunk_48

private theorem mwBlock0_prefix_5 :
    mertensWeightedBlockEval 0 80 = some ⟨743709459979498536, 743709459979498628⟩ := by
  exact @weightedBlock_append 0 64 16 ⟨740375527058530986, 740375527058531073⟩ ⟨3333932920967550, 3333932920967555⟩ mwBlock0_prefix_4 mwChunk_64

private theorem mwBlock0_prefix_6 :
    mertensWeightedBlockEval 0 96 = some ⟨744931831567534700, 744931831567534794⟩ := by
  exact @weightedBlock_append 0 80 16 ⟨743709459979498536, 743709459979498628⟩ ⟨1222371588036164, 1222371588036166⟩ mwBlock0_prefix_5 mwChunk_80

private theorem mwBlock0_prefix_7 :
    mertensWeightedBlockEval 0 112 = some ⟨747131706238469073, 747131706238469172⟩ := by
  exact @weightedBlock_append 0 96 16 ⟨744931831567534700, 744931831567534794⟩ ⟨2199874670934373, 2199874670934378⟩ mwBlock0_prefix_6 mwChunk_96

private theorem mwBlock0_prefix_8 :
    mertensWeightedBlockEval 0 128 = some ⟨747807959469740134, 747807959469740235⟩ := by
  exact @weightedBlock_append 0 112 16 ⟨747131706238469073, 747131706238469172⟩ ⟨676253231271061, 676253231271063⟩ mwBlock0_prefix_7 mwChunk_112

private theorem mwBlock0_prefix_9 :
    mertensWeightedBlockEval 0 144 = some ⟨748615536421792213, 748615536421792317⟩ := by
  exact @weightedBlock_append 0 128 16 ⟨747807959469740134, 747807959469740235⟩ ⟨807576952052079, 807576952052082⟩ mwBlock0_prefix_8 mwChunk_128

private theorem mwBlock0_prefix_10 :
    mertensWeightedBlockEval 0 160 = some ⟨749270410429202645, 749270410429202752⟩ := by
  exact @weightedBlock_append 0 144 16 ⟨748615536421792213, 748615536421792317⟩ ⟨654874007410432, 654874007410435⟩ mwBlock0_prefix_9 mwChunk_144

private theorem mwBlock0_prefix_11 :
    mertensWeightedBlockEval 0 176 = some ⟨749821115120023108, 749821115120023218⟩ := by
  exact @weightedBlock_append 0 160 16 ⟨749270410429202645, 749270410429202752⟩ ⟨550704690820463, 550704690820466⟩ mwBlock0_prefix_10 mwChunk_160

private theorem mwBlock0_prefix_12 :
    mertensWeightedBlockEval 0 192 = some ⟨750288214623621303, 750288214623621416⟩ := by
  exact @weightedBlock_append 0 176 16 ⟨749821115120023108, 749821115120023218⟩ ⟨467099503598195, 467099503598198⟩ mwBlock0_prefix_11 mwChunk_176

private theorem mwBlock0_prefix_13 :
    mertensWeightedBlockEval 0 208 = some ⟨750701403589082758, 750701403589082874⟩ := by
  exact @weightedBlock_append 0 192 16 ⟨750288214623621303, 750288214623621416⟩ ⟨413188965461455, 413188965461458⟩ mwBlock0_prefix_12 mwChunk_192

private theorem mwBlock0_prefix_14 :
    mertensWeightedBlockEval 0 224 = some ⟨750931408317427903, 750931408317428021⟩ := by
  exact @weightedBlock_append 0 208 16 ⟨750701403589082758, 750701403589082874⟩ ⟨230004728345145, 230004728345147⟩ mwBlock0_prefix_13 mwChunk_208

private theorem mwBlock0_prefix_15 :
    mertensWeightedBlockEval 0 240 = some ⟨751338342275467276, 751338342275467398⟩ := by
  exact @weightedBlock_append 0 224 16 ⟨750931408317427903, 750931408317428021⟩ ⟨406933958039373, 406933958039377⟩ mwBlock0_prefix_14 mwChunk_224

private theorem mwBlock0_prefix_16 :
    mertensWeightedBlockEval 0 256 = some ⟨751521224358635548, 751521224358635672⟩ := by
  exact @weightedBlock_append 0 240 16 ⟨751338342275467276, 751338342275467398⟩ ⟨182882083168272, 182882083168274⟩ mwBlock0_prefix_15 mwChunk_240

private theorem mwBlock0_prefix_17 :
    mertensWeightedBlockEval 0 272 = some ⟨751840601315955268, 751840601315955396⟩ := by
  exact @weightedBlock_append 0 256 16 ⟨751521224358635548, 751521224358635672⟩ ⟨319376957319720, 319376957319724⟩ mwBlock0_prefix_16 mwChunk_256

private theorem mwBlock0_prefix_18 :
    mertensWeightedBlockEval 0 288 = some ⟨752056565525447788, 752056565525447919⟩ := by
  exact @weightedBlock_append 0 272 16 ⟨751840601315955268, 751840601315955396⟩ ⟨215964209492520, 215964209492523⟩ mwBlock0_prefix_17 mwChunk_272

private theorem mwBlock0_prefix_19 :
    mertensWeightedBlockEval 0 304 = some ⟨752122956808455608, 752122956808455740⟩ := by
  exact @weightedBlock_append 0 288 16 ⟨752056565525447788, 752056565525447919⟩ ⟨66391283007820, 66391283007821⟩ mwBlock0_prefix_18 mwChunk_288

private theorem mwBlock0_prefix_20 :
    mertensWeightedBlockEval 0 320 = some ⟨752359784985630506, 752359784985630642⟩ := by
  exact @weightedBlock_append 0 304 16 ⟨752122956808455608, 752122956808455740⟩ ⟨236828177174898, 236828177174902⟩ mwBlock0_prefix_19 mwChunk_304

private theorem mwBlock0_prefix_21 :
    mertensWeightedBlockEval 0 336 = some ⟨752412903344830149, 752412903344830286⟩ := by
  exact @weightedBlock_append 0 320 16 ⟨752359784985630506, 752359784985630642⟩ ⟨53118359199643, 53118359199644⟩ mwBlock0_prefix_20 mwChunk_320

private theorem mwBlock0_prefix_22 :
    mertensWeightedBlockEval 0 352 = some ⟨752561231114510330, 752561231114510470⟩ := by
  exact @weightedBlock_append 0 336 16 ⟨752412903344830149, 752412903344830286⟩ ⟨148327769680181, 148327769680184⟩ mwBlock0_prefix_21 mwChunk_336

private theorem mwBlock0_prefix_23 :
    mertensWeightedBlockEval 0 368 = some ⟨752698184861216080, 752698184861216223⟩ := by
  exact @weightedBlock_append 0 352 16 ⟨752561231114510330, 752561231114510470⟩ ⟨136953746705750, 136953746705753⟩ mwBlock0_prefix_22 mwChunk_352

private theorem mwBlock0_prefix_24 :
    mertensWeightedBlockEval 0 384 = some ⟨752822961113647936, 752822961113648082⟩ := by
  exact @weightedBlock_append 0 368 16 ⟨752698184861216080, 752698184861216223⟩ ⟨124776252431856, 124776252431859⟩ mwBlock0_prefix_23 mwChunk_368

private theorem mwBlock0_prefix_25 :
    mertensWeightedBlockEval 0 400 = some ⟨752900535656793322, 752900535656793470⟩ := by
  exact @weightedBlock_append 0 384 16 ⟨752822961113647936, 752822961113648082⟩ ⟨77574543145386, 77574543145388⟩ mwBlock0_prefix_24 mwChunk_384

private theorem mwBlock0_prefix_26 :
    mertensWeightedBlockEval 0 416 = some ⟨752973942385874917, 752973942385875067⟩ := by
  exact @weightedBlock_append 0 400 16 ⟨752900535656793322, 752900535656793470⟩ ⟨73406729081595, 73406729081597⟩ mwBlock0_prefix_25 mwChunk_400

private theorem mwBlock0_prefix_27 :
    mertensWeightedBlockEval 0 432 = some ⟨753075321841544026, 753075321841544179⟩ := by
  exact @weightedBlock_append 0 416 16 ⟨752973942385874917, 752973942385875067⟩ ⟨101379455669109, 101379455669112⟩ mwBlock0_prefix_26 mwChunk_416

private theorem mwBlock0_prefix_28 :
    mertensWeightedBlockEval 0 448 = some ⟨753170540029890206, 753170540029890362⟩ := by
  exact @weightedBlock_append 0 432 16 ⟨753075321841544026, 753075321841544179⟩ ⟨95218188346180, 95218188346183⟩ mwBlock0_prefix_27 mwChunk_432

private theorem mwBlock0_prefix_29 :
    mertensWeightedBlockEval 0 464 = some ⟨753287906981712559, 753287906981712719⟩ := by
  exact @weightedBlock_append 0 448 16 ⟨753170540029890206, 753170540029890362⟩ ⟨117366951822353, 117366951822357⟩ mwBlock0_prefix_28 mwChunk_448

private theorem mwBlock0_prefix_30 :
    mertensWeightedBlockEval 0 480 = some ⟨753343105255208896, 753343105255209058⟩ := by
  exact @weightedBlock_append 0 464 16 ⟨753287906981712559, 753287906981712719⟩ ⟨55198273496337, 55198273496339⟩ mwBlock0_prefix_29 mwChunk_464

private theorem mwBlock0_prefix_31 :
    mertensWeightedBlockEval 0 496 = some ⟨753395006358462139, 753395006358462303⟩ := by
  exact @weightedBlock_append 0 480 16 ⟨753343105255208896, 753343105255209058⟩ ⟨51901103253243, 51901103253245⟩ mwBlock0_prefix_30 mwChunk_480

private theorem mwBlock0_prefix_32 :
    mertensWeightedBlockEval 0 512 = some ⟨753468745336327620, 753468745336327787⟩ := by
  exact @weightedBlock_append 0 496 16 ⟨753395006358462139, 753395006358462303⟩ ⟨73738977865481, 73738977865484⟩ mwBlock0_prefix_31 mwChunk_496

theorem mwBlock0_checked : mertensWeightedBlockEval 0 512 = some mwBlock0 :=
  mwBlock0_prefix_32

end JacobsthalFormal
