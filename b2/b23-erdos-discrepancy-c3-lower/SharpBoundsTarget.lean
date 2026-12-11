/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23ErdosDiscrepancyC3LowerBound (N : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23ErdosDiscrepancyC3LowerBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/b23-erdos-discrepancy-c3-lower/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Erdős discrepancy horizon lower bound for `C = 3`.
    There exists a `±1` sequence `f : ℕ → ℤ` of length `L ≥ N` such that every homogeneous
    arithmetic progression sum `∑_{k=1}^m f(k * d)` with `m * d ≤ L` lies in `[-3, 3]`. -/
def B23ErdosDiscrepancyC3LowerBound (N : ℝ) : Prop :=
  ∃ (L : ℕ) (f : ℕ → ℤ), N ≤ (L : ℝ) ∧
    (∀ n, 1 ≤ n → n ≤ L → f n = 1 ∨ f n = -1) ∧
    (∀ d m : ℕ, 1 ≤ d → 1 ≤ m → m * d ≤ L →
      |∑ k ∈ Finset.Icc 1 m, f (k * d)| ≤ 3)

private def primeMask : ℕ := 93718994089990448072835554464187661193597381642669526783471220125202763009279852636505564060717667557189387893575774680937132141337244338901091734097427302762655954131923264398826776542619522402309625315866591575938219206044335800502767033551915328148605515070074636580975972057606358062305654347992784569710857381684374756123372473265111544086186593069193269983940711521619465480209373325660453187304543649201443275653339643562201144362243570649756894043303396424835521223945257956182153879838293117498449434606231289666714172113530869878255947413723936905602853810357049469809826575433666916387277689632340366337509080535038162860358304722589348944515525169376693488448099680949477981272743969601349255173266646039635727947509548800364948635159260715730390263028394989911863589646925519901427513439649992737529753765339386866858488887280226223981657921265568053193177208245208960972459892245001546403546730898301074597689744179374394661808072404953385836856806304052994153909371443375888943287223885726132330528176631531419018666380939547116619526025827207978389748495281219688969429998351844428335307180628562067204658949943258838646237131865480508626234513800258101152954539830870963148958190722917977759080781200284652336855033496555789809059223656372522720484991881974960232029314918739628334146236742394169353692234648702650430876070229038087000722898510856474251886681553752830137032579032476287785362219898185451906241331576048666108657187994385188568480480824021966523980522070370605033062742580679976134450242687743834279041790615832823828064610450043327626711242910850401849040799501787052534515241019527849449439858928937619742508829515590577068607387379746657214079402991581574923495659520725228926456113796341902676336350463077252620840280952422726989531370494067339749399118727284254466824479803100774311790642520406968615143583526324667815422307328141202574551720995086690054039119796514762820260117662931901548406691932150280252622889427555863545525143070064777116658253498711459591412423796369717452676872322305435171206917836509940000559821056312811107591470727317008792195389392650790089634799307769677752510628916781570519098632610822005272940669878250151376185526419421716192897039601213933538973487206061439021412356040221278588337151949814832064342146971324634351765184505752007494165252483909814876260396029519375256972344872519844319178958559932878178631559410968562085336698635333348727506311716320269956329965918634763165716329362389069081807182522670633336115239521415780184897528457074967620237288389819322710873813267976962947868910233376915890222359668247136418783559977724557540358763529072610119437163341585275481758299784624652447420984655674916850418274394621437346035927932807863086001569156585300797350888678621535835478623813340272126621228474556230363468962762310095213310308338296815424805244022875177831937256892289823114452634954065112757627884010284611645249490826910691891804746869610650323344646627717729952737134630133479825617348937182691389216965001583898971881480300973579617831448960384913177069018924171762417989904226014870726024821950926279645545945287366245711268472006697196622930462568571790956088821665979693605107135116714294928423474682141654159661915530963566279638010087770032231872165858640976745989524339989287956878442134267206002748617957640236402523170584240530283351531477652542443294457797433005939292739502668822815856547836231992662167294199812183954599717023741178140003427315240491244975885288685505586217537696820571818971192737755846725886630099816010381093664112150624194676581546911947279325418130396747730917178824939140907830102507684435006018169277462384861071472719729591670041963200721061835139729311224016590794011563177421889583635540707135178701152031764385128845402133646051875157986153223560116679351288495098283124829761097318875596162949320742151259131379099478146154700627894570671351960454402498130583598412054401088

private def primeSign (n : ℕ) : ℤ :=
  if primeMask.testBit (n - 1) then 1 else -1

private def sign (n : ℕ) : ℤ :=
  (n.primeFactorsList.map primeSign).prod

private theorem sign_list (l : List ℕ) :
    (l.map primeSign).prod = 1 ∨ (l.map primeSign).prod = -1 := by
  induction l with
  | nil => exact Or.inl rfl
  | cons n l ih =>
    simp only [List.map_cons, List.prod_cons]
    have h : primeSign n = 1 ∨ primeSign n = -1 := by
      unfold primeSign
      split <;> simp
    rcases h with h | h <;> rcases ih with ih | ih <;> simp [h, ih]

private theorem sign_mul (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    sign (m * n) = sign m * sign n := by
  simpa only [sign, List.map_append, List.prod_append] using
    ((Nat.perm_primeFactorsList_mul hm hn).map primeSign).prod_eq

private def partialSum : ℕ → ℤ
  | 0 => 0
  | k + 1 => partialSum k + sign (k + 1)

private theorem prefix_eq (m : ℕ) : partialSum m = ∑ k ∈ Finset.Icc 1 m, sign k := by
  induction m with
  | zero => simp [partialSum]
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega)]; simp [partialSum, ih]

private def walk (n : ℕ) (z : ℤ) : ℕ → Option ℤ
  | 0 => if z.natAbs ≤ 3 then some z else none
  | fuel + 1 =>
      if z.natAbs ≤ 3 then walk (n + 1) (z + sign (n + 1)) fuel else none

private theorem walk_sound (fuel n : ℕ) {z w : ℤ}
    (hw : walk n z fuel = some w) (hz : partialSum n = z) :
    partialSum (n + fuel) = w ∧
      ∀ m : ℕ, n ≤ m → m ≤ n + fuel → (partialSum m).natAbs ≤ 3 := by
  have hzgood : z.natAbs ≤ 3 := by
    by_contra hb
    cases fuel <;> simp [walk, hb] at hw
  induction fuel generalizing n z with
  | zero =>
    simp only [walk, if_pos hzgood, Option.some.injEq] at hw
    refine ⟨by simpa using hz.trans hw, ?_⟩
    intro m hm hm'
    have he : m = n := by omega
    simpa [he, hz] using hzgood
  | succ fuel ih =>
    simp only [walk, if_pos hzgood] at hw
    have hNext : partialSum (n + 1) = z + sign (n + 1) := by simp [partialSum, hz]
    have hGoodNext : (z + sign (n + 1)).natAbs ≤ 3 := by
      by_contra hb
      cases fuel <;> simp [walk, hb] at hw
    obtain ⟨ht, hq⟩ := ih (n + 1) hw hNext hGoodNext
    refine ⟨by rwa [show n + (fuel + 1) = n + 1 + fuel by omega], ?_⟩
    intro m hl hu
    by_cases he : m = n
    · simpa [he, hz] using hzgood
    · exact hq m (by omega) (by omega)

private theorem walk_advance {n fuel : ℕ} {z w : ℤ}
    (before : partialSum n = z ∧ ∀ m : ℕ, m ≤ n → (partialSum m).natAbs ≤ 3)
    (hw : walk n z fuel = some w) :
    partialSum (n + fuel) = w ∧ ∀ m : ℕ, m ≤ n + fuel → (partialSum m).natAbs ≤ 3 := by
  obtain ⟨hEnd, hBlock⟩ := walk_sound fuel n hw before.1
  refine ⟨hEnd, ?_⟩
  intro m hm
  by_cases h : m ≤ n
  · exact before.2 m h
  · exact hBlock m (by omega) hm

private theorem certified_through_0 :
    partialSum 0 = 0 ∧ ∀ m : ℕ, m ≤ 0 → (partialSum m).natAbs ≤ 3 := by
  refine ⟨rfl, ?_⟩
  intro m hm
  obtain rfl : m = 0 := by omega
  decide +kernel

set_option maxRecDepth 8192 in
private theorem certified_through_1000 :
    partialSum 1000 = 0 ∧ ∀ m : ℕ, m ≤ 1000 → (partialSum m).natAbs ≤ 3 := by
  have h0 := certified_through_0
  have h1 := walk_advance (n := 0) (fuel := 100)
    (z := 0) (w := 0) h0 (by decide +kernel)
  have h2 := walk_advance (n := 100) (fuel := 100)
    (z := 0) (w := 2) h1 (by decide +kernel)
  have h3 := walk_advance (n := 200) (fuel := 100)
    (z := 2) (w := 0) h2 (by decide +kernel)
  have h4 := walk_advance (n := 300) (fuel := 100)
    (z := 0) (w := -2) h3 (by decide +kernel)
  have h5 := walk_advance (n := 400) (fuel := 100)
    (z := -2) (w := 0) h4 (by decide +kernel)
  have h6 := walk_advance (n := 500) (fuel := 100)
    (z := 0) (w := -2) h5 (by decide +kernel)
  have h7 := walk_advance (n := 600) (fuel := 100)
    (z := -2) (w := 0) h6 (by decide +kernel)
  have h8 := walk_advance (n := 700) (fuel := 100)
    (z := 0) (w := 2) h7 (by decide +kernel)
  have h9 := walk_advance (n := 800) (fuel := 100)
    (z := 2) (w := 0) h8 (by decide +kernel)
  have h10 := walk_advance (n := 900) (fuel := 100)
    (z := 0) (w := 0) h9 (by decide +kernel)
  exact h10

set_option maxRecDepth 8192 in
private theorem certified_through_2000 :
    partialSum 2000 = -2 ∧ ∀ m : ℕ, m ≤ 2000 → (partialSum m).natAbs ≤ 3 := by
  have h0 := certified_through_1000
  have h1 := walk_advance (n := 1000) (fuel := 100)
    (z := 0) (w := -2) h0 (by decide +kernel)
  have h2 := walk_advance (n := 1100) (fuel := 100)
    (z := -2) (w := 0) h1 (by decide +kernel)
  have h3 := walk_advance (n := 1200) (fuel := 100)
    (z := 0) (w := 2) h2 (by decide +kernel)
  have h4 := walk_advance (n := 1300) (fuel := 100)
    (z := 2) (w := -2) h3 (by decide +kernel)
  have h5 := walk_advance (n := 1400) (fuel := 100)
    (z := -2) (w := 0) h4 (by decide +kernel)
  have h6 := walk_advance (n := 1500) (fuel := 100)
    (z := 0) (w := 2) h5 (by decide +kernel)
  have h7 := walk_advance (n := 1600) (fuel := 100)
    (z := 2) (w := 2) h6 (by decide +kernel)
  have h8 := walk_advance (n := 1700) (fuel := 100)
    (z := 2) (w := 0) h7 (by decide +kernel)
  have h9 := walk_advance (n := 1800) (fuel := 100)
    (z := 0) (w := 0) h8 (by decide +kernel)
  have h10 := walk_advance (n := 1900) (fuel := 100)
    (z := 0) (w := -2) h9 (by decide +kernel)
  exact h10

set_option maxRecDepth 8192 in
private theorem certified_through_3000 :
    partialSum 3000 = 0 ∧ ∀ m : ℕ, m ≤ 3000 → (partialSum m).natAbs ≤ 3 := by
  have h0 := certified_through_2000
  have h1 := walk_advance (n := 2000) (fuel := 100)
    (z := -2) (w := 0) h0 (by decide +kernel)
  have h2 := walk_advance (n := 2100) (fuel := 100)
    (z := 0) (w := 2) h1 (by decide +kernel)
  have h3 := walk_advance (n := 2200) (fuel := 100)
    (z := 2) (w := -2) h2 (by decide +kernel)
  have h4 := walk_advance (n := 2300) (fuel := 100)
    (z := -2) (w := -2) h3 (by decide +kernel)
  have h5 := walk_advance (n := 2400) (fuel := 100)
    (z := -2) (w := 2) h4 (by decide +kernel)
  have h6 := walk_advance (n := 2500) (fuel := 100)
    (z := 2) (w := -2) h5 (by decide +kernel)
  have h7 := walk_advance (n := 2600) (fuel := 100)
    (z := -2) (w := 0) h6 (by decide +kernel)
  have h8 := walk_advance (n := 2700) (fuel := 100)
    (z := 0) (w := 0) h7 (by decide +kernel)
  have h9 := walk_advance (n := 2800) (fuel := 100)
    (z := 0) (w := 0) h8 (by decide +kernel)
  have h10 := walk_advance (n := 2900) (fuel := 100)
    (z := 0) (w := 0) h9 (by decide +kernel)
  exact h10

set_option maxRecDepth 8192 in
private theorem certified_through_4000 :
    partialSum 4000 = 2 ∧ ∀ m : ℕ, m ≤ 4000 → (partialSum m).natAbs ≤ 3 := by
  have h0 := certified_through_3000
  have h1 := walk_advance (n := 3000) (fuel := 100)
    (z := 0) (w := 0) h0 (by decide +kernel)
  have h2 := walk_advance (n := 3100) (fuel := 100)
    (z := 0) (w := 0) h1 (by decide +kernel)
  have h3 := walk_advance (n := 3200) (fuel := 100)
    (z := 0) (w := 0) h2 (by decide +kernel)
  have h4 := walk_advance (n := 3300) (fuel := 100)
    (z := 0) (w := 2) h3 (by decide +kernel)
  have h5 := walk_advance (n := 3400) (fuel := 100)
    (z := 2) (w := 0) h4 (by decide +kernel)
  have h6 := walk_advance (n := 3500) (fuel := 100)
    (z := 0) (w := 0) h5 (by decide +kernel)
  have h7 := walk_advance (n := 3600) (fuel := 100)
    (z := 0) (w := 0) h6 (by decide +kernel)
  have h8 := walk_advance (n := 3700) (fuel := 100)
    (z := 0) (w := 2) h7 (by decide +kernel)
  have h9 := walk_advance (n := 3800) (fuel := 100)
    (z := 2) (w := -2) h8 (by decide +kernel)
  have h10 := walk_advance (n := 3900) (fuel := 100)
    (z := -2) (w := 2) h9 (by decide +kernel)
  exact h10

set_option maxRecDepth 8192 in
private theorem certified_through_5000 :
    partialSum 5000 = -2 ∧ ∀ m : ℕ, m ≤ 5000 → (partialSum m).natAbs ≤ 3 := by
  have h0 := certified_through_4000
  have h1 := walk_advance (n := 4000) (fuel := 100)
    (z := 2) (w := -2) h0 (by decide +kernel)
  have h2 := walk_advance (n := 4100) (fuel := 100)
    (z := -2) (w := 0) h1 (by decide +kernel)
  have h3 := walk_advance (n := 4200) (fuel := 100)
    (z := 0) (w := 2) h2 (by decide +kernel)
  have h4 := walk_advance (n := 4300) (fuel := 100)
    (z := 2) (w := 0) h3 (by decide +kernel)
  have h5 := walk_advance (n := 4400) (fuel := 100)
    (z := 0) (w := -2) h4 (by decide +kernel)
  have h6 := walk_advance (n := 4500) (fuel := 100)
    (z := -2) (w := 2) h5 (by decide +kernel)
  have h7 := walk_advance (n := 4600) (fuel := 100)
    (z := 2) (w := 2) h6 (by decide +kernel)
  have h8 := walk_advance (n := 4700) (fuel := 100)
    (z := 2) (w := 0) h7 (by decide +kernel)
  have h9 := walk_advance (n := 4800) (fuel := 100)
    (z := 0) (w := 2) h8 (by decide +kernel)
  have h10 := walk_advance (n := 4900) (fuel := 100)
    (z := 2) (w := -2) h9 (by decide +kernel)
  exact h10

set_option maxRecDepth 8192 in
private theorem certified_through_6000 :
    partialSum 6000 = 0 ∧ ∀ m : ℕ, m ≤ 6000 → (partialSum m).natAbs ≤ 3 := by
  have h0 := certified_through_5000
  have h1 := walk_advance (n := 5000) (fuel := 100)
    (z := -2) (w := -2) h0 (by decide +kernel)
  have h2 := walk_advance (n := 5100) (fuel := 100)
    (z := -2) (w := 2) h1 (by decide +kernel)
  have h3 := walk_advance (n := 5200) (fuel := 100)
    (z := 2) (w := -2) h2 (by decide +kernel)
  have h4 := walk_advance (n := 5300) (fuel := 100)
    (z := -2) (w := 0) h3 (by decide +kernel)
  have h5 := walk_advance (n := 5400) (fuel := 100)
    (z := 0) (w := 2) h4 (by decide +kernel)
  have h6 := walk_advance (n := 5500) (fuel := 100)
    (z := 2) (w := 0) h5 (by decide +kernel)
  have h7 := walk_advance (n := 5600) (fuel := 100)
    (z := 0) (w := -2) h6 (by decide +kernel)
  have h8 := walk_advance (n := 5700) (fuel := 100)
    (z := -2) (w := 2) h7 (by decide +kernel)
  have h9 := walk_advance (n := 5800) (fuel := 100)
    (z := 2) (w := 0) h8 (by decide +kernel)
  have h10 := walk_advance (n := 5900) (fuel := 100)
    (z := 0) (w := 0) h9 (by decide +kernel)
  exact h10

set_option maxRecDepth 8192 in
private theorem certified_through_7000 :
    partialSum 7000 = 0 ∧ ∀ m : ℕ, m ≤ 7000 → (partialSum m).natAbs ≤ 3 := by
  have h0 := certified_through_6000
  have h1 := walk_advance (n := 6000) (fuel := 100)
    (z := 0) (w := 2) h0 (by decide +kernel)
  have h2 := walk_advance (n := 6100) (fuel := 100)
    (z := 2) (w := 0) h1 (by decide +kernel)
  have h3 := walk_advance (n := 6200) (fuel := 100)
    (z := 0) (w := 0) h2 (by decide +kernel)
  have h4 := walk_advance (n := 6300) (fuel := 100)
    (z := 0) (w := 2) h3 (by decide +kernel)
  have h5 := walk_advance (n := 6400) (fuel := 100)
    (z := 2) (w := -2) h4 (by decide +kernel)
  have h6 := walk_advance (n := 6500) (fuel := 100)
    (z := -2) (w := 0) h5 (by decide +kernel)
  have h7 := walk_advance (n := 6600) (fuel := 100)
    (z := 0) (w := -2) h6 (by decide +kernel)
  have h8 := walk_advance (n := 6700) (fuel := 100)
    (z := -2) (w := -2) h7 (by decide +kernel)
  have h9 := walk_advance (n := 6800) (fuel := 100)
    (z := -2) (w := 2) h8 (by decide +kernel)
  have h10 := walk_advance (n := 6900) (fuel := 100)
    (z := 2) (w := 0) h9 (by decide +kernel)
  exact h10

set_option maxRecDepth 8192 in
private theorem certified_through_8000 :
    partialSum 8000 = -2 ∧ ∀ m : ℕ, m ≤ 8000 → (partialSum m).natAbs ≤ 3 := by
  have h0 := certified_through_7000
  have h1 := walk_advance (n := 7000) (fuel := 100)
    (z := 0) (w := -2) h0 (by decide +kernel)
  have h2 := walk_advance (n := 7100) (fuel := 100)
    (z := -2) (w := 0) h1 (by decide +kernel)
  have h3 := walk_advance (n := 7200) (fuel := 100)
    (z := 0) (w := 2) h2 (by decide +kernel)
  have h4 := walk_advance (n := 7300) (fuel := 100)
    (z := 2) (w := 0) h3 (by decide +kernel)
  have h5 := walk_advance (n := 7400) (fuel := 100)
    (z := 0) (w := 0) h4 (by decide +kernel)
  have h6 := walk_advance (n := 7500) (fuel := 100)
    (z := 0) (w := 0) h5 (by decide +kernel)
  have h7 := walk_advance (n := 7600) (fuel := 100)
    (z := 0) (w := 0) h6 (by decide +kernel)
  have h8 := walk_advance (n := 7700) (fuel := 100)
    (z := 0) (w := 2) h7 (by decide +kernel)
  have h9 := walk_advance (n := 7800) (fuel := 100)
    (z := 2) (w := 2) h8 (by decide +kernel)
  have h10 := walk_advance (n := 7900) (fuel := 100)
    (z := 2) (w := -2) h9 (by decide +kernel)
  exact h10

set_option maxRecDepth 8192 in
private theorem certified_through_9000 :
    partialSum 9000 = 2 ∧ ∀ m : ℕ, m ≤ 9000 → (partialSum m).natAbs ≤ 3 := by
  have h0 := certified_through_8000
  have h1 := walk_advance (n := 8000) (fuel := 100)
    (z := -2) (w := -2) h0 (by decide +kernel)
  have h2 := walk_advance (n := 8100) (fuel := 100)
    (z := -2) (w := 2) h1 (by decide +kernel)
  have h3 := walk_advance (n := 8200) (fuel := 100)
    (z := 2) (w := 2) h2 (by decide +kernel)
  have h4 := walk_advance (n := 8300) (fuel := 100)
    (z := 2) (w := 0) h3 (by decide +kernel)
  have h5 := walk_advance (n := 8400) (fuel := 100)
    (z := 0) (w := -2) h4 (by decide +kernel)
  have h6 := walk_advance (n := 8500) (fuel := 100)
    (z := -2) (w := 0) h5 (by decide +kernel)
  have h7 := walk_advance (n := 8600) (fuel := 100)
    (z := 0) (w := 0) h6 (by decide +kernel)
  have h8 := walk_advance (n := 8700) (fuel := 100)
    (z := 0) (w := 0) h7 (by decide +kernel)
  have h9 := walk_advance (n := 8800) (fuel := 100)
    (z := 0) (w := 0) h8 (by decide +kernel)
  have h10 := walk_advance (n := 8900) (fuel := 100)
    (z := 0) (w := 2) h9 (by decide +kernel)
  exact h10

set_option maxRecDepth 8192 in
private theorem certified_through_10000 :
    partialSum 10000 = 0 ∧ ∀ m : ℕ, m ≤ 10000 → (partialSum m).natAbs ≤ 3 := by
  have h0 := certified_through_9000
  have h1 := walk_advance (n := 9000) (fuel := 100)
    (z := 2) (w := 0) h0 (by decide +kernel)
  have h2 := walk_advance (n := 9100) (fuel := 100)
    (z := 0) (w := -2) h1 (by decide +kernel)
  have h3 := walk_advance (n := 9200) (fuel := 100)
    (z := -2) (w := 0) h2 (by decide +kernel)
  have h4 := walk_advance (n := 9300) (fuel := 100)
    (z := 0) (w := -2) h3 (by decide +kernel)
  have h5 := walk_advance (n := 9400) (fuel := 100)
    (z := -2) (w := 0) h4 (by decide +kernel)
  have h6 := walk_advance (n := 9500) (fuel := 100)
    (z := 0) (w := -2) h5 (by decide +kernel)
  have h7 := walk_advance (n := 9600) (fuel := 100)
    (z := -2) (w := -2) h6 (by decide +kernel)
  have h8 := walk_advance (n := 9700) (fuel := 100)
    (z := -2) (w := -2) h7 (by decide +kernel)
  have h9 := walk_advance (n := 9800) (fuel := 100)
    (z := -2) (w := 0) h8 (by decide +kernel)
  have h10 := walk_advance (n := 9900) (fuel := 100)
    (z := 0) (w := 0) h9 (by decide +kernel)
  exact h10

set_option maxRecDepth 8192 in
private theorem certified_through_11000 :
    partialSum 11000 = -2 ∧ ∀ m : ℕ, m ≤ 11000 → (partialSum m).natAbs ≤ 3 := by
  have h0 := certified_through_10000
  have h1 := walk_advance (n := 10000) (fuel := 100)
    (z := 0) (w := 2) h0 (by decide +kernel)
  have h2 := walk_advance (n := 10100) (fuel := 100)
    (z := 2) (w := -2) h1 (by decide +kernel)
  have h3 := walk_advance (n := 10200) (fuel := 100)
    (z := -2) (w := 2) h2 (by decide +kernel)
  have h4 := walk_advance (n := 10300) (fuel := 100)
    (z := 2) (w := -2) h3 (by decide +kernel)
  have h5 := walk_advance (n := 10400) (fuel := 100)
    (z := -2) (w := 2) h4 (by decide +kernel)
  have h6 := walk_advance (n := 10500) (fuel := 100)
    (z := 2) (w := 0) h5 (by decide +kernel)
  have h7 := walk_advance (n := 10600) (fuel := 100)
    (z := 0) (w := 0) h6 (by decide +kernel)
  have h8 := walk_advance (n := 10700) (fuel := 100)
    (z := 0) (w := 0) h7 (by decide +kernel)
  have h9 := walk_advance (n := 10800) (fuel := 100)
    (z := 0) (w := 0) h8 (by decide +kernel)
  have h10 := walk_advance (n := 10900) (fuel := 100)
    (z := 0) (w := -2) h9 (by decide +kernel)
  exact h10

set_option maxRecDepth 8192 in
private theorem certified_through_12000 :
    partialSum 12000 = -2 ∧ ∀ m : ℕ, m ≤ 12000 → (partialSum m).natAbs ≤ 3 := by
  have h0 := certified_through_11000
  have h1 := walk_advance (n := 11000) (fuel := 100)
    (z := -2) (w := 0) h0 (by decide +kernel)
  have h2 := walk_advance (n := 11100) (fuel := 100)
    (z := 0) (w := 0) h1 (by decide +kernel)
  have h3 := walk_advance (n := 11200) (fuel := 100)
    (z := 0) (w := -2) h2 (by decide +kernel)
  have h4 := walk_advance (n := 11300) (fuel := 100)
    (z := -2) (w := 0) h3 (by decide +kernel)
  have h5 := walk_advance (n := 11400) (fuel := 100)
    (z := 0) (w := 2) h4 (by decide +kernel)
  have h6 := walk_advance (n := 11500) (fuel := 100)
    (z := 2) (w := -2) h5 (by decide +kernel)
  have h7 := walk_advance (n := 11600) (fuel := 100)
    (z := -2) (w := 2) h6 (by decide +kernel)
  have h8 := walk_advance (n := 11700) (fuel := 100)
    (z := 2) (w := 0) h7 (by decide +kernel)
  have h9 := walk_advance (n := 11800) (fuel := 100)
    (z := 0) (w := -2) h8 (by decide +kernel)
  have h10 := walk_advance (n := 11900) (fuel := 100)
    (z := -2) (w := -2) h9 (by decide +kernel)
  exact h10

set_option maxRecDepth 8192 in
private theorem certified_through_13000 :
    partialSum 13000 = 2 ∧ ∀ m : ℕ, m ≤ 13000 → (partialSum m).natAbs ≤ 3 := by
  have h0 := certified_through_12000
  have h1 := walk_advance (n := 12000) (fuel := 100)
    (z := -2) (w := 0) h0 (by decide +kernel)
  have h2 := walk_advance (n := 12100) (fuel := 100)
    (z := 0) (w := -2) h1 (by decide +kernel)
  have h3 := walk_advance (n := 12200) (fuel := 100)
    (z := -2) (w := 0) h2 (by decide +kernel)
  have h4 := walk_advance (n := 12300) (fuel := 100)
    (z := 0) (w := 0) h3 (by decide +kernel)
  have h5 := walk_advance (n := 12400) (fuel := 100)
    (z := 0) (w := 0) h4 (by decide +kernel)
  have h6 := walk_advance (n := 12500) (fuel := 100)
    (z := 0) (w := 0) h5 (by decide +kernel)
  have h7 := walk_advance (n := 12600) (fuel := 100)
    (z := 0) (w := 2) h6 (by decide +kernel)
  have h8 := walk_advance (n := 12700) (fuel := 100)
    (z := 2) (w := 0) h7 (by decide +kernel)
  have h9 := walk_advance (n := 12800) (fuel := 100)
    (z := 0) (w := -2) h8 (by decide +kernel)
  have h10 := walk_advance (n := 12900) (fuel := 100)
    (z := -2) (w := 2) h9 (by decide +kernel)
  exact h10

theorem target_bound : B23ErdosDiscrepancyC3LowerBound 13000 := by
  refine ⟨13000, sign, by norm_num, ?_, ?_⟩
  · intro n _ _
    exact sign_list n.primeFactorsList
  · intro d m hd hm hdm
    have hm' : m ≤ 13000 := by
      have h := Nat.mul_le_mul_left m hd
      simp only [Nat.mul_one] at h
      omega
    have hdpos : d ≠ 0 := by omega
    have hs : (∑ k ∈ Finset.Icc 1 m, sign (k * d)) = partialSum m * sign d := by
      rw [prefix_eq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      exact sign_mul k d (by have := (Finset.mem_Icc.mp hk).1; omega) hdpos
    have hc := certified_through_13000.2 m hm'
    have ha : |partialSum m| ≤ (3 : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hc
    rw [hs, abs_mul]
    rcases sign_list d.primeFactorsList with h | h <;>
      change sign d = _ at h <;> simpa [h] using ha

#print axioms target_bound

end SharpBounds
