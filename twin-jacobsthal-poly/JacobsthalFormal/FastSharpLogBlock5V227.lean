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


private theorem mwChunk_2560 : mertensWeightedBlockEval 2560 16 = some ⟨0, 0⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2576 : mertensWeightedBlockEval 2576 16 = some ⟨2352699954252, 2352699954254⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2592 : mertensWeightedBlockEval 2592 16 = some ⟨1169544009979, 1169544009980⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2608 : mertensWeightedBlockEval 2608 16 = some ⟨3451925808250, 3451925808253⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2624 : mertensWeightedBlockEval 2624 16 = some ⟨1136481315518, 1136481315519⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2640 : mertensWeightedBlockEval 2640 16 = some ⟨1125246282350, 1125246282351⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2656 : mertensWeightedBlockEval 2656 16 = some ⟨4452066171727, 4452066171731⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2672 : mertensWeightedBlockEval 2672 16 = some ⟨3292925429272, 3292925429275⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2688 : mertensWeightedBlockEval 2688 16 = some ⟨3267013017503, 3267013017506⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2704 : mertensWeightedBlockEval 2704 16 = some ⟨4299518974331, 4299518974335⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2720 : mertensWeightedBlockEval 2720 16 = some ⟨2123994415880, 2123994415882⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2736 : mertensWeightedBlockEval 2736 16 = some ⟨2102306738425, 2102306738427⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2752 : mertensWeightedBlockEval 2752 16 = some ⟨2080968956709, 2080968956711⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2768 : mertensWeightedBlockEval 2768 16 = some ⟨1028560884450, 1028560884451⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2784 : mertensWeightedBlockEval 2784 16 = some ⟨3054012816017, 3054012816020⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2800 : mertensWeightedBlockEval 2800 16 = some ⟨2022855466045, 2022855466047⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2816 : mertensWeightedBlockEval 2816 16 = some ⟨1000024608829, 1000024608830⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2832 : mertensWeightedBlockEval 2832 16 = some ⟨2963203147123, 2963203147126⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2848 : mertensWeightedBlockEval 2848 16 = some ⟨2927004390130, 2927004390133⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2864 : mertensWeightedBlockEval 2864 16 = some ⟨961311499245, 961311499246⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2880 : mertensWeightedBlockEval 2880 16 = some ⟨956323334831, 956323334832⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2896 : mertensWeightedBlockEval 2896 16 = some ⟨2839416693146, 2839416693149⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2912 : mertensWeightedBlockEval 2912 16 = some ⟨1869932027851, 1869932027853⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2928 : mertensWeightedBlockEval 2928 16 = some ⟨924843808033, 924843808034⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2944 : mertensWeightedBlockEval 2944 16 = some ⟨1830954218534, 1830954218536⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2960 : mertensWeightedBlockEval 2960 16 = some ⟨2724496437357, 2724496437360⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2976 : mertensWeightedBlockEval 2976 16 = some ⟨0, 0⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_2992 : mertensWeightedBlockEval 2992 16 = some ⟨1779786586531, 1779786586533⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3008 : mertensWeightedBlockEval 3008 16 = some ⟨2640461043793, 2640461043796⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3024 : mertensWeightedBlockEval 3024 16 = some ⟨869667758714, 869667758715⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3040 : mertensWeightedBlockEval 3040 16 = some ⟨1730782330786, 1730782330788⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwChunk_3056 : mertensWeightedBlockEval 3056 16 = some ⟨1710702153885, 1710702153887⟩ := by
  norm_num only [mertensWeightedBlockEval, mertensWeightedTermEval] <;> decide +kernel

private theorem mwBlock5_prefix_1 : mertensWeightedBlockEval 2560 16 = some ⟨0, 0⟩ := by
  exact mwChunk_2560

private theorem mwBlock5_prefix_2 : mertensWeightedBlockEval 2560 32 = some ⟨2352699954252, 2352699954254⟩ := by
  exact @weightedBlock_append 2560 16 16 ⟨0, 0⟩ ⟨2352699954252, 2352699954254⟩ mwBlock5_prefix_1 mwChunk_2576

private theorem mwBlock5_prefix_3 : mertensWeightedBlockEval 2560 48 = some ⟨3522243964231, 3522243964234⟩ := by
  exact @weightedBlock_append 2560 32 16 ⟨2352699954252, 2352699954254⟩ ⟨1169544009979, 1169544009980⟩ mwBlock5_prefix_2 mwChunk_2592

private theorem mwBlock5_prefix_4 : mertensWeightedBlockEval 2560 64 = some ⟨6974169772481, 6974169772487⟩ := by
  exact @weightedBlock_append 2560 48 16 ⟨3522243964231, 3522243964234⟩ ⟨3451925808250, 3451925808253⟩ mwBlock5_prefix_3 mwChunk_2608

private theorem mwBlock5_prefix_5 : mertensWeightedBlockEval 2560 80 = some ⟨8110651087999, 8110651088006⟩ := by
  exact @weightedBlock_append 2560 64 16 ⟨6974169772481, 6974169772487⟩ ⟨1136481315518, 1136481315519⟩ mwBlock5_prefix_4 mwChunk_2624

private theorem mwBlock5_prefix_6 : mertensWeightedBlockEval 2560 96 = some ⟨9235897370349, 9235897370357⟩ := by
  exact @weightedBlock_append 2560 80 16 ⟨8110651087999, 8110651088006⟩ ⟨1125246282350, 1125246282351⟩ mwBlock5_prefix_5 mwChunk_2640

private theorem mwBlock5_prefix_7 : mertensWeightedBlockEval 2560 112 = some ⟨13687963542076, 13687963542088⟩ := by
  exact @weightedBlock_append 2560 96 16 ⟨9235897370349, 9235897370357⟩ ⟨4452066171727, 4452066171731⟩ mwBlock5_prefix_6 mwChunk_2656

private theorem mwBlock5_prefix_8 : mertensWeightedBlockEval 2560 128 = some ⟨16980888971348, 16980888971363⟩ := by
  exact @weightedBlock_append 2560 112 16 ⟨13687963542076, 13687963542088⟩ ⟨3292925429272, 3292925429275⟩ mwBlock5_prefix_7 mwChunk_2672

private theorem mwBlock5_prefix_9 : mertensWeightedBlockEval 2560 144 = some ⟨20247901988851, 20247901988869⟩ := by
  exact @weightedBlock_append 2560 128 16 ⟨16980888971348, 16980888971363⟩ ⟨3267013017503, 3267013017506⟩ mwBlock5_prefix_8 mwChunk_2688

private theorem mwBlock5_prefix_10 : mertensWeightedBlockEval 2560 160 = some ⟨24547420963182, 24547420963204⟩ := by
  exact @weightedBlock_append 2560 144 16 ⟨20247901988851, 20247901988869⟩ ⟨4299518974331, 4299518974335⟩ mwBlock5_prefix_9 mwChunk_2704

private theorem mwBlock5_prefix_11 : mertensWeightedBlockEval 2560 176 = some ⟨26671415379062, 26671415379086⟩ := by
  exact @weightedBlock_append 2560 160 16 ⟨24547420963182, 24547420963204⟩ ⟨2123994415880, 2123994415882⟩ mwBlock5_prefix_10 mwChunk_2720

private theorem mwBlock5_prefix_12 : mertensWeightedBlockEval 2560 192 = some ⟨28773722117487, 28773722117513⟩ := by
  exact @weightedBlock_append 2560 176 16 ⟨26671415379062, 26671415379086⟩ ⟨2102306738425, 2102306738427⟩ mwBlock5_prefix_11 mwChunk_2736

private theorem mwBlock5_prefix_13 : mertensWeightedBlockEval 2560 208 = some ⟨30854691074196, 30854691074224⟩ := by
  exact @weightedBlock_append 2560 192 16 ⟨28773722117487, 28773722117513⟩ ⟨2080968956709, 2080968956711⟩ mwBlock5_prefix_12 mwChunk_2752

private theorem mwBlock5_prefix_14 : mertensWeightedBlockEval 2560 224 = some ⟨31883251958646, 31883251958675⟩ := by
  exact @weightedBlock_append 2560 208 16 ⟨30854691074196, 30854691074224⟩ ⟨1028560884450, 1028560884451⟩ mwBlock5_prefix_13 mwChunk_2768

private theorem mwBlock5_prefix_15 : mertensWeightedBlockEval 2560 240 = some ⟨34937264774663, 34937264774695⟩ := by
  exact @weightedBlock_append 2560 224 16 ⟨31883251958646, 31883251958675⟩ ⟨3054012816017, 3054012816020⟩ mwBlock5_prefix_14 mwChunk_2784

private theorem mwBlock5_prefix_16 : mertensWeightedBlockEval 2560 256 = some ⟨36960120240708, 36960120240742⟩ := by
  exact @weightedBlock_append 2560 240 16 ⟨34937264774663, 34937264774695⟩ ⟨2022855466045, 2022855466047⟩ mwBlock5_prefix_15 mwChunk_2800

private theorem mwBlock5_prefix_17 : mertensWeightedBlockEval 2560 272 = some ⟨37960144849537, 37960144849572⟩ := by
  exact @weightedBlock_append 2560 256 16 ⟨36960120240708, 36960120240742⟩ ⟨1000024608829, 1000024608830⟩ mwBlock5_prefix_16 mwChunk_2816

private theorem mwBlock5_prefix_18 : mertensWeightedBlockEval 2560 288 = some ⟨40923347996660, 40923347996698⟩ := by
  exact @weightedBlock_append 2560 272 16 ⟨37960144849537, 37960144849572⟩ ⟨2963203147123, 2963203147126⟩ mwBlock5_prefix_17 mwChunk_2832

private theorem mwBlock5_prefix_19 : mertensWeightedBlockEval 2560 304 = some ⟨43850352386790, 43850352386831⟩ := by
  exact @weightedBlock_append 2560 288 16 ⟨40923347996660, 40923347996698⟩ ⟨2927004390130, 2927004390133⟩ mwBlock5_prefix_18 mwChunk_2848

private theorem mwBlock5_prefix_20 : mertensWeightedBlockEval 2560 320 = some ⟨44811663886035, 44811663886077⟩ := by
  exact @weightedBlock_append 2560 304 16 ⟨43850352386790, 43850352386831⟩ ⟨961311499245, 961311499246⟩ mwBlock5_prefix_19 mwChunk_2864

private theorem mwBlock5_prefix_21 : mertensWeightedBlockEval 2560 336 = some ⟨45767987220866, 45767987220909⟩ := by
  exact @weightedBlock_append 2560 320 16 ⟨44811663886035, 44811663886077⟩ ⟨956323334831, 956323334832⟩ mwBlock5_prefix_20 mwChunk_2880

private theorem mwBlock5_prefix_22 : mertensWeightedBlockEval 2560 352 = some ⟨48607403914012, 48607403914058⟩ := by
  exact @weightedBlock_append 2560 336 16 ⟨45767987220866, 45767987220909⟩ ⟨2839416693146, 2839416693149⟩ mwBlock5_prefix_21 mwChunk_2896

private theorem mwBlock5_prefix_23 : mertensWeightedBlockEval 2560 368 = some ⟨50477335941863, 50477335941911⟩ := by
  exact @weightedBlock_append 2560 352 16 ⟨48607403914012, 48607403914058⟩ ⟨1869932027851, 1869932027853⟩ mwBlock5_prefix_22 mwChunk_2912

private theorem mwBlock5_prefix_24 : mertensWeightedBlockEval 2560 384 = some ⟨51402179749896, 51402179749945⟩ := by
  exact @weightedBlock_append 2560 368 16 ⟨50477335941863, 50477335941911⟩ ⟨924843808033, 924843808034⟩ mwBlock5_prefix_23 mwChunk_2928

private theorem mwBlock5_prefix_25 : mertensWeightedBlockEval 2560 400 = some ⟨53233133968430, 53233133968481⟩ := by
  exact @weightedBlock_append 2560 384 16 ⟨51402179749896, 51402179749945⟩ ⟨1830954218534, 1830954218536⟩ mwBlock5_prefix_24 mwChunk_2944

private theorem mwBlock5_prefix_26 : mertensWeightedBlockEval 2560 416 = some ⟨55957630405787, 55957630405841⟩ := by
  exact @weightedBlock_append 2560 400 16 ⟨53233133968430, 53233133968481⟩ ⟨2724496437357, 2724496437360⟩ mwBlock5_prefix_25 mwChunk_2960

private theorem mwBlock5_prefix_27 : mertensWeightedBlockEval 2560 432 = some ⟨55957630405787, 55957630405841⟩ := by
  exact @weightedBlock_append 2560 416 16 ⟨55957630405787, 55957630405841⟩ ⟨0, 0⟩ mwBlock5_prefix_26 mwChunk_2976

private theorem mwBlock5_prefix_28 : mertensWeightedBlockEval 2560 448 = some ⟨57737416992318, 57737416992374⟩ := by
  exact @weightedBlock_append 2560 432 16 ⟨55957630405787, 55957630405841⟩ ⟨1779786586531, 1779786586533⟩ mwBlock5_prefix_27 mwChunk_2992

private theorem mwBlock5_prefix_29 : mertensWeightedBlockEval 2560 464 = some ⟨60377878036111, 60377878036170⟩ := by
  exact @weightedBlock_append 2560 448 16 ⟨57737416992318, 57737416992374⟩ ⟨2640461043793, 2640461043796⟩ mwBlock5_prefix_28 mwChunk_3008

private theorem mwBlock5_prefix_30 : mertensWeightedBlockEval 2560 480 = some ⟨61247545794825, 61247545794885⟩ := by
  exact @weightedBlock_append 2560 464 16 ⟨60377878036111, 60377878036170⟩ ⟨869667758714, 869667758715⟩ mwBlock5_prefix_29 mwChunk_3024

private theorem mwBlock5_prefix_31 : mertensWeightedBlockEval 2560 496 = some ⟨62978328125611, 62978328125673⟩ := by
  exact @weightedBlock_append 2560 480 16 ⟨61247545794825, 61247545794885⟩ ⟨1730782330786, 1730782330788⟩ mwBlock5_prefix_30 mwChunk_3040

private theorem mwBlock5_prefix_32 : mertensWeightedBlockEval 2560 512 = some ⟨64689030279496, 64689030279560⟩ := by
  exact @weightedBlock_append 2560 496 16 ⟨62978328125611, 62978328125673⟩ ⟨1710702153885, 1710702153887⟩ mwBlock5_prefix_31 mwChunk_3056

theorem mwBlock5_checked : mertensWeightedBlockEval 2560 512 = some mwBlock5 := mwBlock5_prefix_32

end JacobsthalFormal
