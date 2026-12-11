import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cu/b35-cullen-composite-run-n2-to-140/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Exponent n ≥ 2 for Which the Cullen Number C_n = n · 2^n + 1 Is Prime (Cunningham–Cullen 1905) (`min {n >= 2 : Prime (n * 2^n + 1)} = C = 141`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ n : ℕ, 2 ≤ n → (n : ℝ) < C → ¬ Nat.Prime (n * 2 ^ n + 1)) ∧ ∃ n : ℕ, 2 ≤ n ∧ (n : ℝ) ≤ C ∧ Nat.Prime (n * 2 ^ n + 1)

private theorem fermatComposite {p : ℕ} {a : ZMod p} (ha : a ≠ 0)
    (hpow : a ^ (p - 1) ≠ 1) : ¬ p.Prime := by
  intro hp
  letI : Fact p.Prime := ⟨hp⟩
  exact hpow (ZMod.pow_card_sub_one_eq_one ha)

private theorem comp2 : ¬ Nat.Prime 9 := by
  apply fermatComposite (a := (2 : ZMod 9))
  · reduce_mod_char
    decide
  · change (2 : ZMod 9) ^ 8 ≠ 1
    reduce_mod_char
    decide

private theorem comp3 : ¬ Nat.Prime 25 := by
  apply fermatComposite (a := (2 : ZMod 25))
  · reduce_mod_char
    decide
  · change (2 : ZMod 25) ^ 24 ≠ 1
    reduce_mod_char
    decide

private theorem comp4 : ¬ Nat.Prime 65 := by
  apply fermatComposite (a := (2 : ZMod 65))
  · reduce_mod_char
    decide
  · change (2 : ZMod 65) ^ 64 ≠ 1
    reduce_mod_char
    decide

private theorem comp5 : ¬ Nat.Prime 161 := by
  apply fermatComposite (a := (2 : ZMod 161))
  · reduce_mod_char
    decide
  · change (2 : ZMod 161) ^ 160 ≠ 1
    reduce_mod_char
    decide

private theorem comp6 : ¬ Nat.Prime 385 := by
  apply fermatComposite (a := (2 : ZMod 385))
  · reduce_mod_char
    decide
  · change (2 : ZMod 385) ^ 384 ≠ 1
    reduce_mod_char
    decide

private theorem comp7 : ¬ Nat.Prime 897 := by
  apply fermatComposite (a := (2 : ZMod 897))
  · reduce_mod_char
    decide
  · change (2 : ZMod 897) ^ 896 ≠ 1
    reduce_mod_char
    decide

private theorem comp8 : ¬ Nat.Prime 2049 := by
  apply fermatComposite (a := (2 : ZMod 2049))
  · reduce_mod_char
    decide
  · change (2 : ZMod 2049) ^ 2048 ≠ 1
    reduce_mod_char
    decide

private theorem comp9 : ¬ Nat.Prime 4609 := by
  apply fermatComposite (a := (2 : ZMod 4609))
  · reduce_mod_char
    decide
  · change (2 : ZMod 4609) ^ 4608 ≠ 1
    reduce_mod_char
    decide

private theorem comp10 : ¬ Nat.Prime 10241 := by
  apply fermatComposite (a := (2 : ZMod 10241))
  · reduce_mod_char
    decide
  · change (2 : ZMod 10241) ^ 10240 ≠ 1
    reduce_mod_char
    decide

private theorem comp11 : ¬ Nat.Prime 22529 := by
  apply fermatComposite (a := (2 : ZMod 22529))
  · reduce_mod_char
    decide
  · change (2 : ZMod 22529) ^ 22528 ≠ 1
    reduce_mod_char
    decide

private theorem comp12 : ¬ Nat.Prime 49153 := by
  apply fermatComposite (a := (2 : ZMod 49153))
  · reduce_mod_char
    decide
  · change (2 : ZMod 49153) ^ 49152 ≠ 1
    reduce_mod_char
    decide

private theorem comp13 : ¬ Nat.Prime 106497 := by
  apply fermatComposite (a := (2 : ZMod 106497))
  · reduce_mod_char
    decide
  · change (2 : ZMod 106497) ^ 106496 ≠ 1
    reduce_mod_char
    decide

private theorem comp14 : ¬ Nat.Prime 229377 := by
  apply fermatComposite (a := (2 : ZMod 229377))
  · reduce_mod_char
    decide
  · change (2 : ZMod 229377) ^ 229376 ≠ 1
    reduce_mod_char
    decide

private theorem comp15 : ¬ Nat.Prime 491521 := by
  apply fermatComposite (a := (2 : ZMod 491521))
  · reduce_mod_char
    decide
  · change (2 : ZMod 491521) ^ 491520 ≠ 1
    reduce_mod_char
    decide

private theorem comp16 : ¬ Nat.Prime 1048577 := by
  apply fermatComposite (a := (2 : ZMod 1048577))
  · reduce_mod_char
    decide
  · change (2 : ZMod 1048577) ^ 1048576 ≠ 1
    reduce_mod_char
    decide

private theorem comp17 : ¬ Nat.Prime 2228225 := by
  apply fermatComposite (a := (2 : ZMod 2228225))
  · reduce_mod_char
    decide
  · change (2 : ZMod 2228225) ^ 2228224 ≠ 1
    reduce_mod_char
    decide

private theorem comp18 : ¬ Nat.Prime 4718593 := by
  apply fermatComposite (a := (2 : ZMod 4718593))
  · reduce_mod_char
    decide
  · change (2 : ZMod 4718593) ^ 4718592 ≠ 1
    reduce_mod_char
    decide

private theorem comp19 : ¬ Nat.Prime 9961473 := by
  apply fermatComposite (a := (2 : ZMod 9961473))
  · reduce_mod_char
    decide
  · change (2 : ZMod 9961473) ^ 9961472 ≠ 1
    reduce_mod_char
    decide

private theorem comp20 : ¬ Nat.Prime 20971521 := by
  apply fermatComposite (a := (2 : ZMod 20971521))
  · reduce_mod_char
    decide
  · change (2 : ZMod 20971521) ^ 20971520 ≠ 1
    reduce_mod_char
    decide

private theorem comp21 : ¬ Nat.Prime 44040193 := by
  apply fermatComposite (a := (2 : ZMod 44040193))
  · reduce_mod_char
    decide
  · change (2 : ZMod 44040193) ^ 44040192 ≠ 1
    reduce_mod_char
    decide

private theorem comp22 : ¬ Nat.Prime 92274689 := by
  apply fermatComposite (a := (2 : ZMod 92274689))
  · reduce_mod_char
    decide
  · change (2 : ZMod 92274689) ^ 92274688 ≠ 1
    reduce_mod_char
    decide

private theorem comp23 : ¬ Nat.Prime 192937985 := by
  apply fermatComposite (a := (2 : ZMod 192937985))
  · reduce_mod_char
    decide
  · change (2 : ZMod 192937985) ^ 192937984 ≠ 1
    reduce_mod_char
    decide

private theorem comp24 : ¬ Nat.Prime 402653185 := by
  apply fermatComposite (a := (2 : ZMod 402653185))
  · reduce_mod_char
    decide
  · change (2 : ZMod 402653185) ^ 402653184 ≠ 1
    reduce_mod_char
    decide

private theorem comp25 : ¬ Nat.Prime 838860801 := by
  apply fermatComposite (a := (2 : ZMod 838860801))
  · reduce_mod_char
    decide
  · change (2 : ZMod 838860801) ^ 838860800 ≠ 1
    reduce_mod_char
    decide

private theorem comp26 : ¬ Nat.Prime 1744830465 := by
  apply fermatComposite (a := (2 : ZMod 1744830465))
  · reduce_mod_char
    decide
  · change (2 : ZMod 1744830465) ^ 1744830464 ≠ 1
    reduce_mod_char
    decide

private theorem comp27 : ¬ Nat.Prime 3623878657 := by
  apply fermatComposite (a := (2 : ZMod 3623878657))
  · reduce_mod_char
    decide
  · change (2 : ZMod 3623878657) ^ 3623878656 ≠ 1
    reduce_mod_char
    decide

private theorem comp28 : ¬ Nat.Prime 7516192769 := by
  apply fermatComposite (a := (2 : ZMod 7516192769))
  · reduce_mod_char
    decide
  · change (2 : ZMod 7516192769) ^ 7516192768 ≠ 1
    reduce_mod_char
    decide

private theorem comp29 : ¬ Nat.Prime 15569256449 := by
  apply fermatComposite (a := (2 : ZMod 15569256449))
  · reduce_mod_char
    decide
  · change (2 : ZMod 15569256449) ^ 15569256448 ≠ 1
    reduce_mod_char
    decide

private theorem comp30 : ¬ Nat.Prime 32212254721 := by
  apply fermatComposite (a := (2 : ZMod 32212254721))
  · reduce_mod_char
    decide
  · change (2 : ZMod 32212254721) ^ 32212254720 ≠ 1
    reduce_mod_char
    decide

private theorem comp31 : ¬ Nat.Prime 66571993089 := by
  apply fermatComposite (a := (2 : ZMod 66571993089))
  · reduce_mod_char
    decide
  · change (2 : ZMod 66571993089) ^ 66571993088 ≠ 1
    reduce_mod_char
    decide

private theorem comp32 : ¬ Nat.Prime 137438953473 := by
  apply fermatComposite (a := (2 : ZMod 137438953473))
  · reduce_mod_char
    decide
  · change (2 : ZMod 137438953473) ^ 137438953472 ≠ 1
    reduce_mod_char
    decide

private theorem comp33 : ¬ Nat.Prime 283467841537 := by
  apply fermatComposite (a := (2 : ZMod 283467841537))
  · reduce_mod_char
    decide
  · change (2 : ZMod 283467841537) ^ 283467841536 ≠ 1
    reduce_mod_char
    decide

private theorem comp34 : ¬ Nat.Prime 584115552257 := by
  apply fermatComposite (a := (2 : ZMod 584115552257))
  · reduce_mod_char
    decide
  · change (2 : ZMod 584115552257) ^ 584115552256 ≠ 1
    reduce_mod_char
    decide

private theorem comp35 : ¬ Nat.Prime 1202590842881 := by
  apply fermatComposite (a := (2 : ZMod 1202590842881))
  · reduce_mod_char
    decide
  · change (2 : ZMod 1202590842881) ^ 1202590842880 ≠ 1
    reduce_mod_char
    decide

private theorem comp36 : ¬ Nat.Prime 2473901162497 := by
  apply fermatComposite (a := (2 : ZMod 2473901162497))
  · reduce_mod_char
    decide
  · change (2 : ZMod 2473901162497) ^ 2473901162496 ≠ 1
    reduce_mod_char
    decide

private theorem comp37 : ¬ Nat.Prime 5085241278465 := by
  apply fermatComposite (a := (2 : ZMod 5085241278465))
  · reduce_mod_char
    decide
  · change (2 : ZMod 5085241278465) ^ 5085241278464 ≠ 1
    reduce_mod_char
    decide

private theorem comp38 : ¬ Nat.Prime 10445360463873 := by
  apply fermatComposite (a := (2 : ZMod 10445360463873))
  · reduce_mod_char
    decide
  · change (2 : ZMod 10445360463873) ^ 10445360463872 ≠ 1
    reduce_mod_char
    decide

private theorem comp39 : ¬ Nat.Prime 21440476741633 := by
  apply fermatComposite (a := (2 : ZMod 21440476741633))
  · reduce_mod_char
    decide
  · change (2 : ZMod 21440476741633) ^ 21440476741632 ≠ 1
    reduce_mod_char
    decide

private theorem comp40 : ¬ Nat.Prime 43980465111041 := by
  apply fermatComposite (a := (2 : ZMod 43980465111041))
  · reduce_mod_char
    decide
  · change (2 : ZMod 43980465111041) ^ 43980465111040 ≠ 1
    reduce_mod_char
    decide

private theorem comp41 : ¬ Nat.Prime 90159953477633 := by
  apply fermatComposite (a := (2 : ZMod 90159953477633))
  · reduce_mod_char
    decide
  · change (2 : ZMod 90159953477633) ^ 90159953477632 ≠ 1
    reduce_mod_char
    decide

private theorem comp42 : ¬ Nat.Prime 184717953466369 := by
  apply fermatComposite (a := (2 : ZMod 184717953466369))
  · reduce_mod_char
    decide
  · change (2 : ZMod 184717953466369) ^ 184717953466368 ≠ 1
    reduce_mod_char
    decide

private theorem comp43 : ¬ Nat.Prime 378231999954945 := by
  apply fermatComposite (a := (2 : ZMod 378231999954945))
  · reduce_mod_char
    decide
  · change (2 : ZMod 378231999954945) ^ 378231999954944 ≠ 1
    reduce_mod_char
    decide

private theorem comp44 : ¬ Nat.Prime 774056185954305 := by
  apply fermatComposite (a := (2 : ZMod 774056185954305))
  · reduce_mod_char
    decide
  · change (2 : ZMod 774056185954305) ^ 774056185954304 ≠ 1
    reduce_mod_char
    decide

private theorem comp45 : ¬ Nat.Prime 1583296743997441 := by
  apply fermatComposite (a := (2 : ZMod 1583296743997441))
  · reduce_mod_char
    decide
  · change (2 : ZMod 1583296743997441) ^ 1583296743997440 ≠ 1
    reduce_mod_char
    decide

private theorem comp46 : ¬ Nat.Prime 3236962232172545 := by
  apply fermatComposite (a := (2 : ZMod 3236962232172545))
  · reduce_mod_char
    decide
  · change (2 : ZMod 3236962232172545) ^ 3236962232172544 ≠ 1
    reduce_mod_char
    decide

private theorem comp47 : ¬ Nat.Prime 6614661952700417 := by
  apply fermatComposite (a := (2 : ZMod 6614661952700417))
  · reduce_mod_char
    decide
  · change (2 : ZMod 6614661952700417) ^ 6614661952700416 ≠ 1
    reduce_mod_char
    decide

private theorem comp48 : ¬ Nat.Prime 13510798882111489 := by
  apply fermatComposite (a := (2 : ZMod 13510798882111489))
  · reduce_mod_char
    decide
  · change (2 : ZMod 13510798882111489) ^ 13510798882111488 ≠ 1
    reduce_mod_char
    decide

private theorem comp49 : ¬ Nat.Prime 27584547717644289 := by
  apply fermatComposite (a := (2 : ZMod 27584547717644289))
  · reduce_mod_char
    decide
  · change (2 : ZMod 27584547717644289) ^ 27584547717644288 ≠ 1
    reduce_mod_char
    decide

private theorem comp50 : ¬ Nat.Prime 56294995342131201 := by
  apply fermatComposite (a := (2 : ZMod 56294995342131201))
  · reduce_mod_char
    decide
  · change (2 : ZMod 56294995342131201) ^ 56294995342131200 ≠ 1
    reduce_mod_char
    decide

private theorem comp51 : ¬ Nat.Prime 114841790497947649 := by
  apply fermatComposite (a := (2 : ZMod 114841790497947649))
  · reduce_mod_char
    decide
  · change (2 : ZMod 114841790497947649) ^ 114841790497947648 ≠ 1
    reduce_mod_char
    decide

private theorem comp52 : ¬ Nat.Prime 234187180623265793 := by
  apply fermatComposite (a := (2 : ZMod 234187180623265793))
  · reduce_mod_char
    decide
  · change (2 : ZMod 234187180623265793) ^ 234187180623265792 ≠ 1
    reduce_mod_char
    decide

private theorem comp53 : ¬ Nat.Prime 477381560501272577 := by
  apply fermatComposite (a := (2 : ZMod 477381560501272577))
  · reduce_mod_char
    decide
  · change (2 : ZMod 477381560501272577) ^ 477381560501272576 ≠ 1
    reduce_mod_char
    decide

private theorem comp54 : ¬ Nat.Prime 972777519512027137 := by
  apply fermatComposite (a := (2 : ZMod 972777519512027137))
  · reduce_mod_char
    decide
  · change (2 : ZMod 972777519512027137) ^ 972777519512027136 ≠ 1
    reduce_mod_char
    decide

private theorem comp55 : ¬ Nat.Prime 1981583836043018241 := by
  apply fermatComposite (a := (2 : ZMod 1981583836043018241))
  · reduce_mod_char
    decide
  · change (2 : ZMod 1981583836043018241) ^ 1981583836043018240 ≠ 1
    reduce_mod_char
    decide

private theorem comp56 : ¬ Nat.Prime 4035225266123964417 := by
  apply fermatComposite (a := (2 : ZMod 4035225266123964417))
  · reduce_mod_char
    decide
  · change (2 : ZMod 4035225266123964417) ^ 4035225266123964416 ≠ 1
    reduce_mod_char
    decide

private theorem comp57 : ¬ Nat.Prime 8214565720323784705 := by
  apply fermatComposite (a := (2 : ZMod 8214565720323784705))
  · reduce_mod_char
    decide
  · change (2 : ZMod 8214565720323784705) ^ 8214565720323784704 ≠ 1
    reduce_mod_char
    decide

private theorem comp58 : ¬ Nat.Prime 16717361816799281153 := by
  apply fermatComposite (a := (2 : ZMod 16717361816799281153))
  · reduce_mod_char
    decide
  · change (2 : ZMod 16717361816799281153) ^ 16717361816799281152 ≠ 1
    reduce_mod_char
    decide

private theorem comp59 : ¬ Nat.Prime 34011184385901985793 := by
  apply fermatComposite (a := (2 : ZMod 34011184385901985793))
  · reduce_mod_char
    decide
  · change (2 : ZMod 34011184385901985793) ^ 34011184385901985792 ≠ 1
    reduce_mod_char
    decide

private theorem comp60 : ¬ Nat.Prime 69175290276410818561 := by
  apply fermatComposite (a := (2 : ZMod 69175290276410818561))
  · reduce_mod_char
    decide
  · change (2 : ZMod 69175290276410818561) ^ 69175290276410818560 ≠ 1
    reduce_mod_char
    decide

private theorem comp61 : ¬ Nat.Prime 140656423562035331073 := by
  apply fermatComposite (a := (2 : ZMod 140656423562035331073))
  · reduce_mod_char
    decide
  · change (2 : ZMod 140656423562035331073) ^ 140656423562035331072 ≠ 1
    reduce_mod_char
    decide

private theorem comp62 : ¬ Nat.Prime 285924533142498050049 := by
  apply fermatComposite (a := (2 : ZMod 285924533142498050049))
  · reduce_mod_char
    decide
  · change (2 : ZMod 285924533142498050049) ^ 285924533142498050048 ≠ 1
    reduce_mod_char
    decide

private theorem comp63 : ¬ Nat.Prime 581072438321850875905 := by
  apply fermatComposite (a := (2 : ZMod 581072438321850875905))
  · reduce_mod_char
    decide
  · change (2 : ZMod 581072438321850875905) ^ 581072438321850875904 ≠ 1
    reduce_mod_char
    decide

private theorem comp64 : ¬ Nat.Prime 1180591620717411303425 := by
  apply fermatComposite (a := (2 : ZMod 1180591620717411303425))
  · reduce_mod_char
    decide
  · change (2 : ZMod 1180591620717411303425) ^ 1180591620717411303424 ≠ 1
    reduce_mod_char
    decide

private theorem comp65 : ¬ Nat.Prime 2398076729582241710081 := by
  apply fermatComposite (a := (2 : ZMod 2398076729582241710081))
  · reduce_mod_char
    decide
  · change (2 : ZMod 2398076729582241710081) ^ 2398076729582241710080 ≠ 1
    reduce_mod_char
    decide

private theorem comp66 : ¬ Nat.Prime 4869940435459321626625 := by
  apply fermatComposite (a := (2 : ZMod 4869940435459321626625))
  · reduce_mod_char
    decide
  · change (2 : ZMod 4869940435459321626625) ^ 4869940435459321626624 ≠ 1
    reduce_mod_char
    decide

private theorem comp67 : ¬ Nat.Prime 9887454823508319666177 := by
  apply fermatComposite (a := (2 : ZMod 9887454823508319666177))
  · reduce_mod_char
    decide
  · change (2 : ZMod 9887454823508319666177) ^ 9887454823508319666176 ≠ 1
    reduce_mod_char
    decide

private theorem comp68 : ¬ Nat.Prime 20070057552195992158209 := by
  apply fermatComposite (a := (2 : ZMod 20070057552195992158209))
  · reduce_mod_char
    decide
  · change (2 : ZMod 20070057552195992158209) ^ 20070057552195992158208 ≠ 1
    reduce_mod_char
    decide

private theorem comp69 : ¬ Nat.Prime 40730410914750689968129 := by
  apply fermatComposite (a := (2 : ZMod 40730410914750689968129))
  · reduce_mod_char
    decide
  · change (2 : ZMod 40730410914750689968129) ^ 40730410914750689968128 ≠ 1
    reduce_mod_char
    decide

private theorem comp70 : ¬ Nat.Prime 82641413450218791239681 := by
  apply fermatComposite (a := (2 : ZMod 82641413450218791239681))
  · reduce_mod_char
    decide
  · change (2 : ZMod 82641413450218791239681) ^ 82641413450218791239680 ≠ 1
    reduce_mod_char
    decide

private theorem comp71 : ¬ Nat.Prime 167644010141872405086209 := by
  apply fermatComposite (a := (2 : ZMod 167644010141872405086209))
  · reduce_mod_char
    decide
  · change (2 : ZMod 167644010141872405086209) ^ 167644010141872405086208 ≠ 1
    reduce_mod_char
    decide

private theorem comp72 : ¬ Nat.Prime 340010386766614455386113 := by
  apply fermatComposite (a := (2 : ZMod 340010386766614455386113))
  · reduce_mod_char
    decide
  · change (2 : ZMod 340010386766614455386113) ^ 340010386766614455386112 ≠ 1
    reduce_mod_char
    decide

private theorem comp73 : ¬ Nat.Prime 689465506498968201199617 := by
  apply fermatComposite (a := (2 : ZMod 689465506498968201199617))
  · reduce_mod_char
    decide
  · change (2 : ZMod 689465506498968201199617) ^ 689465506498968201199616 ≠ 1
    reduce_mod_char
    decide

private theorem comp74 : ¬ Nat.Prime 1397820478929414983254017 := by
  apply fermatComposite (a := (2 : ZMod 1397820478929414983254017))
  · reduce_mod_char
    decide
  · change (2 : ZMod 1397820478929414983254017) ^ 1397820478929414983254016 ≠ 1
    reduce_mod_char
    decide

private theorem comp75 : ¬ Nat.Prime 2833419889721787128217601 := by
  apply fermatComposite (a := (2 : ZMod 2833419889721787128217601))
  · reduce_mod_char
    decide
  · change (2 : ZMod 2833419889721787128217601) ^ 2833419889721787128217600 ≠ 1
    reduce_mod_char
    decide

private theorem comp76 : ¬ Nat.Prime 5742397643169488579854337 := by
  apply fermatComposite (a := (2 : ZMod 5742397643169488579854337))
  · reduce_mod_char
    decide
  · change (2 : ZMod 5742397643169488579854337) ^ 5742397643169488579854336 ≠ 1
    reduce_mod_char
    decide

private theorem comp77 : ¬ Nat.Prime 11635911013790805806546945 := by
  apply fermatComposite (a := (2 : ZMod 11635911013790805806546945))
  · reduce_mod_char
    decide
  · change (2 : ZMod 11635911013790805806546945) ^ 11635911013790805806546944 ≠ 1
    reduce_mod_char
    decide

private theorem comp78 : ¬ Nat.Prime 23574053482485268906770433 := by
  apply fermatComposite (a := (2 : ZMod 23574053482485268906770433))
  · reduce_mod_char
    decide
  · change (2 : ZMod 23574053482485268906770433) ^ 23574053482485268906770432 ≠ 1
    reduce_mod_char
    decide

private theorem comp79 : ¬ Nat.Prime 47752569874777852400893953 := by
  apply fermatComposite (a := (2 : ZMod 47752569874777852400893953))
  · reduce_mod_char
    decide
  · change (2 : ZMod 47752569874777852400893953) ^ 47752569874777852400893952 ≠ 1
    reduce_mod_char
    decide

private theorem comp80 : ¬ Nat.Prime 96714065569170333976494081 := by
  apply fermatComposite (a := (2 : ZMod 96714065569170333976494081))
  · reduce_mod_char
    decide
  · change (2 : ZMod 96714065569170333976494081) ^ 96714065569170333976494080 ≠ 1
    reduce_mod_char
    decide

private theorem comp81 : ¬ Nat.Prime 195845982777569926302400513 := by
  apply fermatComposite (a := (2 : ZMod 195845982777569926302400513))
  · reduce_mod_char
    decide
  · change (2 : ZMod 195845982777569926302400513) ^ 195845982777569926302400512 ≠ 1
    reduce_mod_char
    decide

private theorem comp82 : ¬ Nat.Prime 396527668833598369303625729 := by
  apply fermatComposite (a := (2 : ZMod 396527668833598369303625729))
  · reduce_mod_char
    decide
  · change (2 : ZMod 396527668833598369303625729) ^ 396527668833598369303625728 ≠ 1
    reduce_mod_char
    decide

private theorem comp83 : ¬ Nat.Prime 802726744224113772004900865 := by
  apply fermatComposite (a := (2 : ZMod 802726744224113772004900865))
  · reduce_mod_char
    decide
  · change (2 : ZMod 802726744224113772004900865) ^ 802726744224113772004900864 ≠ 1
    reduce_mod_char
    decide

private theorem comp84 : ¬ Nat.Prime 1624796301562061610805100545 := by
  apply fermatComposite (a := (2 : ZMod 1624796301562061610805100545))
  · reduce_mod_char
    decide
  · change (2 : ZMod 1624796301562061610805100545) ^ 1624796301562061610805100544 ≠ 1
    reduce_mod_char
    decide

private theorem comp85 : ¬ Nat.Prime 3288278229351791355200798721 := by
  apply fermatComposite (a := (2 : ZMod 3288278229351791355200798721))
  · reduce_mod_char
    decide
  · change (2 : ZMod 3288278229351791355200798721) ^ 3288278229351791355200798720 ≠ 1
    reduce_mod_char
    decide

private theorem comp86 : ¬ Nat.Prime 6653927711158918977582792705 := by
  apply fermatComposite (a := (2 : ZMod 6653927711158918977582792705))
  · reduce_mod_char
    decide
  · change (2 : ZMod 6653927711158918977582792705) ^ 6653927711158918977582792704 ≠ 1
    reduce_mod_char
    decide

private theorem comp87 : ¬ Nat.Prime 13462597927228510489527975937 := by
  apply fermatComposite (a := (2 : ZMod 13462597927228510489527975937))
  · reduce_mod_char
    decide
  · change (2 : ZMod 13462597927228510489527975937) ^ 13462597927228510489527975936 ≠ 1
    reduce_mod_char
    decide

private theorem comp88 : ¬ Nat.Prime 27234680864278366047780732929 := by
  apply fermatComposite (a := (2 : ZMod 27234680864278366047780732929))
  · reduce_mod_char
    decide
  · change (2 : ZMod 27234680864278366047780732929) ^ 27234680864278366047780732928 ≠ 1
    reduce_mod_char
    decide

private theorem comp89 : ¬ Nat.Prime 55088331748199422233011027969 := by
  apply fermatComposite (a := (2 : ZMod 55088331748199422233011027969))
  · reduce_mod_char
    decide
  · change (2 : ZMod 55088331748199422233011027969) ^ 55088331748199422233011027968 ≠ 1
    reduce_mod_char
    decide

private theorem comp90 : ¬ Nat.Prime 111414603535684224740921180161 := by
  apply fermatComposite (a := (2 : ZMod 111414603535684224740921180161))
  · reduce_mod_char
    decide
  · change (2 : ZMod 111414603535684224740921180161) ^ 111414603535684224740921180160 ≠ 1
    reduce_mod_char
    decide

private theorem comp91 : ¬ Nat.Prime 225305087149939210031640608769 := by
  apply fermatComposite (a := (2 : ZMod 225305087149939210031640608769))
  · reduce_mod_char
    decide
  · change (2 : ZMod 225305087149939210031640608769) ^ 225305087149939210031640608768 ≠ 1
    reduce_mod_char
    decide

private theorem comp92 : ¬ Nat.Prime 455561934457019941162877714433 := by
  apply fermatComposite (a := (2 : ZMod 455561934457019941162877714433))
  · reduce_mod_char
    decide
  · change (2 : ZMod 455561934457019941162877714433) ^ 455561934457019941162877714432 ≠ 1
    reduce_mod_char
    decide

private theorem comp93 : ¬ Nat.Prime 921027389228322924524948422657 := by
  apply fermatComposite (a := (2 : ZMod 921027389228322924524948422657))
  · reduce_mod_char
    decide
  · change (2 : ZMod 921027389228322924524948422657) ^ 921027389228322924524948422656 ≠ 1
    reduce_mod_char
    decide

private theorem comp94 : ¬ Nat.Prime 1861861819085211933448282832897 := by
  apply fermatComposite (a := (2 : ZMod 1861861819085211933448282832897))
  · reduce_mod_char
    decide
  · change (2 : ZMod 1861861819085211933448282832897) ^ 1861861819085211933448282832896 ≠ 1
    reduce_mod_char
    decide

private theorem comp95 : ¬ Nat.Prime 3763337719427556035693337640961 := by
  apply fermatComposite (a := (2 : ZMod 3763337719427556035693337640961))
  · reduce_mod_char
    decide
  · change (2 : ZMod 3763337719427556035693337640961) ^ 3763337719427556035693337640960 ≠ 1
    reduce_mod_char
    decide

private theorem comp96 : ¬ Nat.Prime 7605903601369376408980219232257 := by
  apply fermatComposite (a := (2 : ZMod 7605903601369376408980219232257))
  · reduce_mod_char
    decide
  · change (2 : ZMod 7605903601369376408980219232257) ^ 7605903601369376408980219232256 ≠ 1
    reduce_mod_char
    decide

private theorem comp97 : ¬ Nat.Prime 15370263527767281493147526365185 := by
  apply fermatComposite (a := (2 : ZMod 15370263527767281493147526365185))
  · reduce_mod_char
    decide
  · change (2 : ZMod 15370263527767281493147526365185) ^ 15370263527767281493147526365184 ≠ 1
    reduce_mod_char
    decide

private theorem comp98 : ¬ Nat.Prime 31057439705591620336669228531713 := by
  apply fermatComposite (a := (2 : ZMod 31057439705591620336669228531713))
  · reduce_mod_char
    decide
  · change (2 : ZMod 31057439705591620336669228531713) ^ 31057439705591620336669228531712 ≠ 1
    reduce_mod_char
    decide

private theorem comp99 : ¬ Nat.Prime 62748704711297355374086808666113 := by
  apply fermatComposite (a := (2 : ZMod 62748704711297355374086808666113))
  · reduce_mod_char
    decide
  · change (2 : ZMod 62748704711297355374086808666113) ^ 62748704711297355374086808666112 ≠ 1
    reduce_mod_char
    decide

private theorem comp100 : ¬ Nat.Prime 126765060022822940149670320537601 := by
  apply fermatComposite (a := (2 : ZMod 126765060022822940149670320537601))
  · reduce_mod_char
    decide
  · change (2 : ZMod 126765060022822940149670320537601) ^ 126765060022822940149670320537600 ≠ 1
    reduce_mod_char
    decide

private theorem comp101 : ¬ Nat.Prime 256065421246102339102334047485953 := by
  apply fermatComposite (a := (2 : ZMod 256065421246102339102334047485953))
  · reduce_mod_char
    decide
  · change (2 : ZMod 256065421246102339102334047485953) ^ 256065421246102339102334047485952 ≠ 1
    reduce_mod_char
    decide

private theorem comp102 : ¬ Nat.Prime 517201444893117595810654907793409 := by
  apply fermatComposite (a := (2 : ZMod 517201444893117595810654907793409))
  · reduce_mod_char
    decide
  · change (2 : ZMod 517201444893117595810654907793409) ^ 517201444893117595810654907793408 ≠ 1
    reduce_mod_char
    decide

private theorem comp103 : ¬ Nat.Prime 1044544094588061026833283441229825 := by
  apply fermatComposite (a := (2 : ZMod 1044544094588061026833283441229825))
  · reduce_mod_char
    decide
  · change (2 : ZMod 1044544094588061026833283441229825) ^ 1044544094588061026833283441229824 ≠ 1
    reduce_mod_char
    decide

private theorem comp104 : ¬ Nat.Prime 2109370598779773724090514133745665 := by
  apply fermatComposite (a := (2 : ZMod 2109370598779773724090514133745665))
  · reduce_mod_char
    decide
  · change (2 : ZMod 2109370598779773724090514133745665) ^ 2109370598779773724090514133745664 ≠ 1
    reduce_mod_char
    decide

private theorem comp105 : ¬ Nat.Prime 4259306016766850789028922770063361 := by
  apply fermatComposite (a := (2 : ZMod 4259306016766850789028922770063361))
  · reduce_mod_char
    decide
  · change (2 : ZMod 4259306016766850789028922770063361) ^ 4259306016766850789028922770063360 ≠ 1
    reduce_mod_char
    decide

private theorem comp106 : ¬ Nat.Prime 8599741671948308259753634545270785 := by
  apply fermatComposite (a := (2 : ZMod 8599741671948308259753634545270785))
  · reduce_mod_char
    decide
  · change (2 : ZMod 8599741671948308259753634545270785) ^ 8599741671948308259753634545270784 ≠ 1
    reduce_mod_char
    decide

private theorem comp107 : ¬ Nat.Prime 17361742620725829882898847100829697 := by
  apply fermatComposite (a := (2 : ZMod 17361742620725829882898847100829697))
  · reduce_mod_char
    decide
  · change (2 : ZMod 17361742620725829882898847100829697) ^ 17361742620725829882898847100829696 ≠ 1
    reduce_mod_char
    decide

private theorem comp108 : ¬ Nat.Prime 35048003795110086492580850222235649 := by
  apply fermatComposite (a := (2 : ZMod 35048003795110086492580850222235649))
  · reduce_mod_char
    decide
  · change (2 : ZMod 35048003795110086492580850222235649) ^ 35048003795110086492580850222235648 ≠ 1
    reduce_mod_char
    decide

private theorem comp109 : ¬ Nat.Prime 70745044697537026438728012485623809 := by
  apply fermatComposite (a := (2 : ZMod 70745044697537026438728012485623809))
  · reduce_mod_char
    decide
  · change (2 : ZMod 70745044697537026438728012485623809) ^ 70745044697537026438728012485623808 ≠ 1
    reduce_mod_char
    decide

private theorem comp110 : ¬ Nat.Prime 142788163609707759784588649053552641 := by
  apply fermatComposite (a := (2 : ZMod 142788163609707759784588649053552641))
  · reduce_mod_char
    decide
  · change (2 : ZMod 142788163609707759784588649053552641) ^ 142788163609707759784588649053552640 ≠ 1
    reduce_mod_char
    decide

private theorem comp111 : ¬ Nat.Prime 288172475648682933383442546271715329 := by
  apply fermatComposite (a := (2 : ZMod 288172475648682933383442546271715329))
  · reduce_mod_char
    decide
  · change (2 : ZMod 288172475648682933383442546271715329) ^ 288172475648682933383442546271715328 ≠ 1
    reduce_mod_char
    decide

private theorem comp112 : ¬ Nat.Prime 581537248155900694395415588872650753 := by
  apply fermatComposite (a := (2 : ZMod 581537248155900694395415588872650753))
  · reduce_mod_char
    decide
  · change (2 : ZMod 581537248155900694395415588872650753) ^ 581537248155900694395415588872650752 ≠ 1
    reduce_mod_char
    decide

private theorem comp113 : ¬ Nat.Prime 1173459090028871044047892170403741697 := by
  apply fermatComposite (a := (2 : ZMod 1173459090028871044047892170403741697))
  · reduce_mod_char
    decide
  · change (2 : ZMod 1173459090028871044047892170403741697) ^ 1173459090028871044047892170403741696 ≠ 1
    reduce_mod_char
    decide

private theorem comp114 : ¬ Nat.Prime 2367687367491881398609906326124363777 := by
  apply fermatComposite (a := (2 : ZMod 2367687367491881398609906326124363777))
  · reduce_mod_char
    decide
  · change (2 : ZMod 2367687367491881398609906326124363777) ^ 2367687367491881398609906326124363776 ≠ 1
    reduce_mod_char
    decide

private theorem comp115 : ¬ Nat.Prime 4776913109852041418248056622882488321 := by
  apply fermatComposite (a := (2 : ZMod 4776913109852041418248056622882488321))
  · reduce_mod_char
    decide
  · change (2 : ZMod 4776913109852041418248056622882488321) ^ 4776913109852041418248056622882488320 ≠ 1
    reduce_mod_char
    decide

private theorem comp116 : ¬ Nat.Prime 9636902969440640078552601187032498177 := by
  apply fermatComposite (a := (2 : ZMod 9636902969440640078552601187032498177))
  · reduce_mod_char
    decide
  · change (2 : ZMod 9636902969440640078552601187032498177) ^ 9636902969440640078552601187032498176 ≠ 1
    reduce_mod_char
    decide

private theorem comp117 : ¬ Nat.Prime 19439959438354394641218178256600039425 := by
  apply fermatComposite (a := (2 : ZMod 19439959438354394641218178256600039425))
  · reduce_mod_char
    decide
  · change (2 : ZMod 19439959438354394641218178256600039425) ^ 19439959438354394641218178256600039424 ≠ 1
    reduce_mod_char
    decide

private theorem comp118 : ¬ Nat.Prime 39212225875655018250662308278270164993 := by
  apply fermatComposite (a := (2 : ZMod 39212225875655018250662308278270164993))
  · reduce_mod_char
    decide
  · change (2 : ZMod 39212225875655018250662308278270164993) ^ 39212225875655018250662308278270164992 ≠ 1
    reduce_mod_char
    decide

private theorem comp119 : ¬ Nat.Prime 79089065749202494437776520086680502273 := by
  apply fermatComposite (a := (2 : ZMod 79089065749202494437776520086680502273))
  · reduce_mod_char
    decide
  · change (2 : ZMod 79089065749202494437776520086680502273) ^ 79089065749202494437776520086680502272 ≠ 1
    reduce_mod_char
    decide

private theorem comp120 : ¬ Nat.Prime 159507359494189904748456847233641349121 := by
  apply fermatComposite (a := (2 : ZMod 159507359494189904748456847233641349121))
  · reduce_mod_char
    decide
  · change (2 : ZMod 159507359494189904748456847233641349121) ^ 159507359494189904748456847233641349120 ≠ 1
    reduce_mod_char
    decide

private theorem comp121 : ¬ Nat.Prime 321673174979949641242721308587843387393 := by
  apply fermatComposite (a := (2 : ZMod 321673174979949641242721308587843387393))
  · reduce_mod_char
    decide
  · change (2 : ZMod 321673174979949641242721308587843387393) ^ 321673174979949641242721308587843387392 ≠ 1
    reduce_mod_char
    decide

private theorem comp122 : ¬ Nat.Prime 648663261943038945977057845416808153089 := by
  apply fermatComposite (a := (2 : ZMod 648663261943038945977057845416808153089))
  · reduce_mod_char
    decide
  · change (2 : ZMod 648663261943038945977057845416808153089) ^ 648663261943038945977057845416808153088 ≠ 1
    reduce_mod_char
    decide

private theorem comp123 : ¬ Nat.Prime 1307960347852357218937346147315859062785 := by
  apply fermatComposite (a := (2 : ZMod 1307960347852357218937346147315859062785))
  · reduce_mod_char
    decide
  · change (2 : ZMod 1307960347852357218937346147315859062785) ^ 1307960347852357218937346147315859062784 ≠ 1
    reduce_mod_char
    decide

private theorem comp124 : ¬ Nat.Prime 2637188343637273091841153207596203638785 := by
  apply fermatComposite (a := (2 : ZMod 2637188343637273091841153207596203638785))
  · reduce_mod_char
    decide
  · change (2 : ZMod 2637188343637273091841153207596203638785) ^ 2637188343637273091841153207596203638784 ≠ 1
    reduce_mod_char
    decide

private theorem comp125 : ¬ Nat.Prime 5316911983139663491615228241121378304001 := by
  apply fermatComposite (a := (2 : ZMod 5316911983139663491615228241121378304001))
  · reduce_mod_char
    decide
  · change (2 : ZMod 5316911983139663491615228241121378304001) ^ 5316911983139663491615228241121378304000 ≠ 1
    reduce_mod_char
    decide

private theorem comp126 : ¬ Nat.Prime 10718894558009561599096300134100698660865 := by
  apply fermatComposite (a := (2 : ZMod 10718894558009561599096300134100698660865))
  · reduce_mod_char
    decide
  · change (2 : ZMod 10718894558009561599096300134100698660865) ^ 10718894558009561599096300134100698660864 ≠ 1
    reduce_mod_char
    decide

private theorem comp127 : ¬ Nat.Prime 21607930299479592429924287571917281427457 := by
  apply fermatComposite (a := (2 : ZMod 21607930299479592429924287571917281427457))
  · reduce_mod_char
    decide
  · change (2 : ZMod 21607930299479592429924287571917281427457) ^ 21607930299479592429924287571917281427456 ≠ 1
    reduce_mod_char
    decide

private theorem comp128 : ¬ Nat.Prime 43556142965880123323311949751266331066369 := by
  apply fermatComposite (a := (2 : ZMod 43556142965880123323311949751266331066369))
  · reduce_mod_char
    decide
  · change (2 : ZMod 43556142965880123323311949751266331066369) ^ 43556142965880123323311949751266331066368 ≠ 1
    reduce_mod_char
    decide

private theorem comp129 : ¬ Nat.Prime 87792850665602123573550648717396198555649 := by
  apply fermatComposite (a := (2 : ZMod 87792850665602123573550648717396198555649))
  · reduce_mod_char
    decide
  · change (2 : ZMod 87792850665602123573550648717396198555649) ^ 87792850665602123573550648717396198555648 ≠ 1
    reduce_mod_char
    decide

private theorem comp130 : ¬ Nat.Prime 176946830798888001000954795864519469957121 := by
  apply fermatComposite (a := (2 : ZMod 176946830798888001000954795864519469957121))
  · reduce_mod_char
    decide
  · change (2 : ZMod 176946830798888001000954795864519469957121) ^ 176946830798888001000954795864519469957120 ≠ 1
    reduce_mod_char
    decide

private theorem comp131 : ¬ Nat.Prime 356615920533143509709616588588493085605889 := by
  apply fermatComposite (a := (2 : ZMod 356615920533143509709616588588493085605889))
  · reduce_mod_char
    decide
  · change (2 : ZMod 356615920533143509709616588588493085605889) ^ 356615920533143509709616588588493085605888 ≠ 1
    reduce_mod_char
    decide

private theorem comp132 : ¬ Nat.Prime 718676358937022034834647170895894462595073 := by
  apply fermatComposite (a := (2 : ZMod 718676358937022034834647170895894462595073))
  · reduce_mod_char
    decide
  · change (2 : ZMod 718676358937022034834647170895894462595073) ^ 718676358937022034834647170895894462595072 ≠ 1
    reduce_mod_char
    decide

private theorem comp133 : ¬ Nat.Prime 1448241753615514100500122329229605507956737 := by
  apply fermatComposite (a := (2 : ZMod 1448241753615514100500122329229605507956737))
  · reduce_mod_char
    decide
  · change (2 : ZMod 1448241753615514100500122329229605507956737) ^ 1448241753615514100500122329229605507956736 ≠ 1
    reduce_mod_char
    decide

private theorem comp134 : ¬ Nat.Prime 2918261578713968262661900633334844181446657 := by
  apply fermatComposite (a := (2 : ZMod 2918261578713968262661900633334844181446657))
  · reduce_mod_char
    decide
  · change (2 : ZMod 2918261578713968262661900633334844181446657) ^ 2918261578713968262661900633334844181446656 ≠ 1
    reduce_mod_char
    decide

private theorem comp135 : ¬ Nat.Prime 5880079300393816648647113216420954693959681 := by
  apply fermatComposite (a := (2 : ZMod 5880079300393816648647113216420954693959681))
  · reduce_mod_char
    decide
  · change (2 : ZMod 5880079300393816648647113216420954693959681) ^ 5880079300393816648647113216420954693959680 ≠ 1
    reduce_mod_char
    decide

private theorem comp136 : ¬ Nat.Prime 11847270886719393543940850332344442050052097 := by
  apply fermatComposite (a := (2 : ZMod 11847270886719393543940850332344442050052097))
  · reduce_mod_char
    decide
  · change (2 : ZMod 11847270886719393543940850332344442050052097) ^ 11847270886719393543940850332344442050052096 ≠ 1
    reduce_mod_char
    decide

private theorem comp137 : ¬ Nat.Prime 23868766345302307581174948463693949424369665 := by
  apply fermatComposite (a := (2 : ZMod 23868766345302307581174948463693949424369665))
  · reduce_mod_char
    decide
  · change (2 : ZMod 23868766345302307581174948463693949424369665) ^ 23868766345302307581174948463693949424369664 ≠ 1
    reduce_mod_char
    decide

private theorem comp138 : ¬ Nat.Prime 48085981834331656148936392525398029497270273 := by
  apply fermatComposite (a := (2 : ZMod 48085981834331656148936392525398029497270273))
  · reduce_mod_char
    decide
  · change (2 : ZMod 48085981834331656148936392525398029497270273) ^ 48085981834331656148936392525398029497270272 ≠ 1
    reduce_mod_char
    decide

private theorem comp139 : ¬ Nat.Prime 96868861956117394271045776246816320291602433 := by
  apply fermatComposite (a := (2 : ZMod 96868861956117394271045776246816320291602433))
  · reduce_mod_char
    decide
  · change (2 : ZMod 96868861956117394271045776246816320291602433) ^ 96868861956117394271045776246816320291602432 ≠ 1
    reduce_mod_char
    decide

private theorem comp140 : ¬ Nat.Prime 195131520487142952488437534885673163177328641 := by
  apply fermatComposite (a := (2 : ZMod 195131520487142952488437534885673163177328641))
  · reduce_mod_char
    decide
  · change (2 : ZMod 195131520487142952488437534885673163177328641) ^ 195131520487142952488437534885673163177328640 ≠ 1
    reduce_mod_char
    decide

private theorem primeCullen141 : Nat.Prime 393050634124102232869567034555427371542904833 := by
  apply lucas_primality 393050634124102232869567034555427371542904833 (15 : ZMod 393050634124102232869567034555427371542904833)
  · change (15 : ZMod 393050634124102232869567034555427371542904833) ^ 393050634124102232869567034555427371542904832 = 1
    reduce_mod_char
  · intro q hq hd
    have hd' : q ∣ 141 * 2 ^ 141 := hd
    have hqs : q = 2 ∨ q = 3 ∨ q = 47 := by
      rcases hq.dvd_mul.mp hd' with h141 | h2
      · have h337 : q ∣ 3 * 47 := h141
        rcases hq.dvd_mul.mp h337 with h3 | h47
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp h3))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)).mp h47))
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))
    rcases hqs with rfl | rfl | rfl
    · change (15 : ZMod 393050634124102232869567034555427371542904833) ^ 196525317062051116434783517277713685771452416 ≠ 1
      reduce_mod_char
      decide
    · change (15 : ZMod 393050634124102232869567034555427371542904833) ^ 131016878041367410956522344851809123847634944 ≠ 1
      reduce_mod_char
      decide
    · change (15 : ZMod 393050634124102232869567034555427371542904833) ^ 8362779449448983678075894352243135564742656 ≠ 1
      reduce_mod_char
      decide

theorem target_bound : target_pred (141) := by
  constructor
  · intro n hlo hn
    have hlt : n < 141 := by exact_mod_cast hn
    have hhi : n ≤ 140 := by omega
    interval_cases n
    · exact comp2
    · exact comp3
    · exact comp4
    · exact comp5
    · exact comp6
    · exact comp7
    · exact comp8
    · exact comp9
    · exact comp10
    · exact comp11
    · exact comp12
    · exact comp13
    · exact comp14
    · exact comp15
    · exact comp16
    · exact comp17
    · exact comp18
    · exact comp19
    · exact comp20
    · exact comp21
    · exact comp22
    · exact comp23
    · exact comp24
    · exact comp25
    · exact comp26
    · exact comp27
    · exact comp28
    · exact comp29
    · exact comp30
    · exact comp31
    · exact comp32
    · exact comp33
    · exact comp34
    · exact comp35
    · exact comp36
    · exact comp37
    · exact comp38
    · exact comp39
    · exact comp40
    · exact comp41
    · exact comp42
    · exact comp43
    · exact comp44
    · exact comp45
    · exact comp46
    · exact comp47
    · exact comp48
    · exact comp49
    · exact comp50
    · exact comp51
    · exact comp52
    · exact comp53
    · exact comp54
    · exact comp55
    · exact comp56
    · exact comp57
    · exact comp58
    · exact comp59
    · exact comp60
    · exact comp61
    · exact comp62
    · exact comp63
    · exact comp64
    · exact comp65
    · exact comp66
    · exact comp67
    · exact comp68
    · exact comp69
    · exact comp70
    · exact comp71
    · exact comp72
    · exact comp73
    · exact comp74
    · exact comp75
    · exact comp76
    · exact comp77
    · exact comp78
    · exact comp79
    · exact comp80
    · exact comp81
    · exact comp82
    · exact comp83
    · exact comp84
    · exact comp85
    · exact comp86
    · exact comp87
    · exact comp88
    · exact comp89
    · exact comp90
    · exact comp91
    · exact comp92
    · exact comp93
    · exact comp94
    · exact comp95
    · exact comp96
    · exact comp97
    · exact comp98
    · exact comp99
    · exact comp100
    · exact comp101
    · exact comp102
    · exact comp103
    · exact comp104
    · exact comp105
    · exact comp106
    · exact comp107
    · exact comp108
    · exact comp109
    · exact comp110
    · exact comp111
    · exact comp112
    · exact comp113
    · exact comp114
    · exact comp115
    · exact comp116
    · exact comp117
    · exact comp118
    · exact comp119
    · exact comp120
    · exact comp121
    · exact comp122
    · exact comp123
    · exact comp124
    · exact comp125
    · exact comp126
    · exact comp127
    · exact comp128
    · exact comp129
    · exact comp130
    · exact comp131
    · exact comp132
    · exact comp133
    · exact comp134
    · exact comp135
    · exact comp136
    · exact comp137
    · exact comp138
    · exact comp139
    · exact comp140
  · exact ⟨141, by decide, le_rfl, primeCullen141⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
