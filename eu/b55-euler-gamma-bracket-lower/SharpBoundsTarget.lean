import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Euler–Mascheroni Constant Lower Bound `C ≤ γ`. -/
def target_pred (C : ℝ) : Prop :=
  C ≤ Real.eulerMascheroniConstant

end SharpBounds

namespace SharpBounds

open Filter
open scoped Topology

private noncomputable def correction (x : ℝ) : ℝ :=
  -(1 / (2*x)) + 1 / (12*x^2)

private noncomputable def fourth (x : ℝ) : ℝ := 1 / (32*x^4)

private theorem expansion {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    let d := 1-u^2
    let err := Real.log ((1+u)/(1-u)) - 2*u/d + 4*u^3/(3*d^2)
    0 ≤ err ∧ err ≤ 4*u^5*(1+u^2)/d^4 := by
  dsimp
  let d : ℝ := 1-u^2
  change 0 ≤ Real.log ((1+u)/(1-u)) - 2*u/d + 4*u^3/(3*d^2) ∧
    Real.log ((1+u)/(1-u)) - 2*u/d + 4*u^3/(3*d^2) ≤ 4*u^5*(1+u^2)/d^4
  have hd : 0 < d := by
    dsimp [d]
    nlinarith [mul_pos (sub_pos.mpr hu1) (show 0 < 1+u by positivity)]
  have hd1 : d ≤ 1 := by dsimp [d]; linarith [sq_nonneg u]
  have hlo := Real.sum_range_le_log_div hu hu1 2
  have hhi := Real.log_div_le_sum_range_add hu hu1 2
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hmain : 2*(u+u^3/3) - 2*u/d + 4*u^3/(3*d^2) =
      2*u^5*(1+u^2)/(3*d^2) := by
    field_simp [hd.ne'] <;> dsimp [d] <;> ring
  have hcombine : 2*u^5*(1+u^2)/(3*d^2) + 2*(u^5/d) =
      u^5 * ((2/3)*(1+u^2) + 2*d)/d^2 := by field_simp [hd.ne'] <;> ring
  have hcoeff : (2/3:ℝ)*(1+u^2) + 2*d ≤ 4*(1+u^2) := by
    nlinarith [sq_nonneg u]
  have hpower : d^4 ≤ d^2 := by
    have hs : d^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hd.le hd1 2
    calc
      d^4 = d^2*d^2 := by ring
      _ ≤ d^2*1 := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = _ := mul_one _
  constructor
  · have hpos : 0 ≤ 2*u^5*(1+u^2)/(3*d^2) := by positivity
    linarith only [hlo,hmain,hpos]
  · calc
      _ ≤ 2*u^5*(1+u^2)/(3*d^2) + 2*(u^5/d) := by
        change Real.log ((1+u)/(1-u)) - 2*u/d + 4*u^3/(3*d^2) ≤ _
        change (1/2:ℝ)*Real.log ((1+u)/(1-u)) ≤ u+u^3/3+u^5/d at hhi
        linarith only [hhi,hmain]
      _ = _ := hcombine
      _ ≤ 4*u^5*(1+u^2)/d^2 := by
        apply (div_le_div_iff_of_pos_right (pow_pos hd 2)).2
        calc
          _ ≤ u^5*(4*(1+u^2)) := mul_le_mul_of_nonneg_left hcoeff (pow_nonneg hu _)
          _ = _ := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hd 4) hpower

private theorem realStep {x : ℝ} (hx : 0 < x) :
    let step := Real.log ((x+1)/x) - 1/(x+1) + correction x - correction (x+1)
    0 ≤ step ∧ step ≤ fourth x - fourth (x+1) := by
  let u : ℝ := 1/(2*x+1)
  have ha : 1 < 2*x+1 := by linarith
  have hm : 0 < x+1 := by positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u < 1 := by
    exact (div_lt_iff₀ (by positivity : (0:ℝ)<2*x+1)).2 (by simpa using ha)
  have hd : 0 < 1-u^2 := by
    nlinarith [mul_pos (sub_pos.mpr hu1) (show 0 < 1+u by positivity)]
  have hn : 0 < 1-u := sub_pos.mpr hu1
  have hp : 0 < 2*x+1 := by positivity
  have harg : (1+u)/(1-u) = (x+1)/x := by
    field_simp [hx.ne', hn.ne']
    dsimp [u]
    field_simp [hp.ne']
    <;> ring
  have hstep : -(1/(x+1)) + correction x - correction (x+1) =
      -(2*u/(1-u^2)) + 4*u^3/(3*(1-u^2)^2) := by
    unfold correction
    field_simp [hx.ne', hm.ne', hd.ne']
    dsimp [u]
    field_simp [hp.ne']
    <;> ring
  have hfourth : fourth x - fourth (x+1) = 4*u^5*(1+u^2)/(1-u^2)^4 := by
    unfold fourth
    field_simp [hx.ne', hm.ne', hd.ne']
    dsimp [u]
    field_simp [hp.ne']
    <;> ring
  dsimp
  rw [← harg,hfourth,show Real.log ((1+u)/(1-u)) - 1/(x+1) +
      correction x - correction (x+1) =
      Real.log ((1+u)/(1-u)) + (-(1/(x+1)) + correction x - correction (x+1)) by ring,
      hstep]
  simpa only [sub_eq_add_neg, add_assoc] using expansion hu hu1

private noncomputable def corrected (n : ℕ) : ℝ :=
  (harmonic (n+1) : ℝ) - Real.log (n+1:ℕ) + correction (n+1:ℕ)

private theorem sequenceStep (n : ℕ) :
    0 ≤ corrected n - corrected (n+1) ∧
    corrected n - corrected (n+1) ≤ fourth (n+1:ℕ) - fourth (n+1+1:ℕ) := by
  have hx : (0:ℝ) < (n+1:ℕ) := by positivity
  have hm : (0:ℝ) < (n+1+1:ℕ) := by positivity
  have he : corrected n - corrected (n+1) =
      Real.log (((n+1:ℕ):ℝ)+1) - Real.log (n+1:ℕ) - 1/(((n+1:ℕ):ℝ)+1) +
      correction (n+1:ℕ) - correction (((n+1:ℕ):ℝ)+1) := by
    unfold corrected
    rw [harmonic_succ (n+1)]
    push_cast
    simp only [one_div]
    ring
  rw [he, ← Real.log_div (show (((n+1:ℕ):ℝ)+1) ≠ 0 by positivity) hx.ne']
  push_cast at hx ⊢
  simpa only [Nat.cast_succ] using realStep hx

private theorem correctedLimit :
    Tendsto corrected atTop (𝓝 Real.eulerMascheroniConstant) := by
  have ha := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have hv := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have h2 := (tendsto_const_nhds (x := (-1/2:ℝ))).mul hv
  have h12 := (tendsto_const_nhds (x := (1/12:ℝ))).mul (hv.pow 2)
  have ht := ha.add (h2.add h12)
  simp only [Function.comp_apply, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
    add_zero] at ht
  refine ht.congr fun n => ?_
  unfold corrected correction
  ring

private theorem enclosure (n : ℕ) :
    corrected n - fourth (n+1:ℕ) ≤ Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant ≤ corrected n := by
  have hv := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have h32 := (tendsto_const_nhds (x := (1/32:ℝ))).mul (hv.pow 4)
  have h4 : Tendsto (fun n : ℕ => fourth (n+1:ℕ)) atTop (𝓝 0) := by
    simp only [Function.comp_apply, zero_pow (by decide : (4:ℕ) ≠ 0), mul_zero] at h32
    refine h32.congr fun n => ?_
    unfold fourth
    ring
  have hlim := correctedLimit.sub h4
  simp only [sub_zero] at hlim
  have hmono : Monotone (fun n : ℕ => corrected n - fourth (n+1:ℕ)) :=
    monotone_nat_of_le_succ fun n => by linarith only [(sequenceStep n).2]
  have hanti : Antitone corrected :=
    antitone_nat_of_succ_le fun n => by linarith only [(sequenceStep n).1]
  exact ⟨hmono.ge_of_tendsto hlim n, hanti.le_of_tendsto correctedLimit n⟩
private theorem harmonic0 : harmonic 0 = 0 := harmonic_zero

private theorem harmonic1 : harmonic 1 = (1/1) := by
  rw [show harmonic 1 = _ from harmonic_succ 0, harmonic0]
  norm_num

private theorem harmonic2 : harmonic 2 = (3/2) := by
  rw [show harmonic 2 = _ from harmonic_succ 1, harmonic1]
  norm_num

private theorem harmonic3 : harmonic 3 = (11/6) := by
  rw [show harmonic 3 = _ from harmonic_succ 2, harmonic2]
  norm_num

private theorem harmonic4 : harmonic 4 = (25/12) := by
  rw [show harmonic 4 = _ from harmonic_succ 3, harmonic3]
  norm_num

private theorem harmonic5 : harmonic 5 = (137/60) := by
  rw [show harmonic 5 = _ from harmonic_succ 4, harmonic4]
  norm_num

private theorem harmonic6 : harmonic 6 = (49/20) := by
  rw [show harmonic 6 = _ from harmonic_succ 5, harmonic5]
  norm_num

private theorem harmonic7 : harmonic 7 = (363/140) := by
  rw [show harmonic 7 = _ from harmonic_succ 6, harmonic6]
  norm_num

private theorem harmonic8 : harmonic 8 = (761/280) := by
  rw [show harmonic 8 = _ from harmonic_succ 7, harmonic7]
  norm_num

private theorem harmonic9 : harmonic 9 = (7129/2520) := by
  rw [show harmonic 9 = _ from harmonic_succ 8, harmonic8]
  norm_num

private theorem harmonic10 : harmonic 10 = (7381/2520) := by
  rw [show harmonic 10 = _ from harmonic_succ 9, harmonic9]
  norm_num

private theorem harmonic11 : harmonic 11 = (83711/27720) := by
  rw [show harmonic 11 = _ from harmonic_succ 10, harmonic10]
  norm_num

private theorem harmonic12 : harmonic 12 = (86021/27720) := by
  rw [show harmonic 12 = _ from harmonic_succ 11, harmonic11]
  norm_num

private theorem harmonic13 : harmonic 13 = (1145993/360360) := by
  rw [show harmonic 13 = _ from harmonic_succ 12, harmonic12]
  norm_num

private theorem harmonic14 : harmonic 14 = (1171733/360360) := by
  rw [show harmonic 14 = _ from harmonic_succ 13, harmonic13]
  norm_num

private theorem harmonic15 : harmonic 15 = (1195757/360360) := by
  rw [show harmonic 15 = _ from harmonic_succ 14, harmonic14]
  norm_num

private theorem harmonic16 : harmonic 16 = (2436559/720720) := by
  rw [show harmonic 16 = _ from harmonic_succ 15, harmonic15]
  norm_num

private theorem harmonic17 : harmonic 17 = (42142223/12252240) := by
  rw [show harmonic 17 = _ from harmonic_succ 16, harmonic16]
  norm_num

private theorem harmonic18 : harmonic 18 = (14274301/4084080) := by
  rw [show harmonic 18 = _ from harmonic_succ 17, harmonic17]
  norm_num

private theorem harmonic19 : harmonic 19 = (275295799/77597520) := by
  rw [show harmonic 19 = _ from harmonic_succ 18, harmonic18]
  norm_num

private theorem harmonic20 : harmonic 20 = (55835135/15519504) := by
  rw [show harmonic 20 = _ from harmonic_succ 19, harmonic19]
  norm_num

private theorem harmonic21 : harmonic 21 = (18858053/5173168) := by
  rw [show harmonic 21 = _ from harmonic_succ 20, harmonic20]
  norm_num

private theorem harmonic22 : harmonic 22 = (19093197/5173168) := by
  rw [show harmonic 22 = _ from harmonic_succ 21, harmonic21]
  norm_num

private theorem harmonic23 : harmonic 23 = (444316699/118982864) := by
  rw [show harmonic 23 = _ from harmonic_succ 22, harmonic22]
  norm_num

private theorem harmonic24 : harmonic 24 = (1347822955/356948592) := by
  rw [show harmonic 24 = _ from harmonic_succ 23, harmonic23]
  norm_num

private theorem harmonic25 : harmonic 25 = (34052522467/8923714800) := by
  rw [show harmonic 25 = _ from harmonic_succ 24, harmonic24]
  norm_num

private theorem harmonic26 : harmonic 26 = (34395742267/8923714800) := by
  rw [show harmonic 26 = _ from harmonic_succ 25, harmonic25]
  norm_num

private theorem harmonic27 : harmonic 27 = (312536252003/80313433200) := by
  rw [show harmonic 27 = _ from harmonic_succ 26, harmonic26]
  norm_num

private theorem harmonic28 : harmonic 28 = (315404588903/80313433200) := by
  rw [show harmonic 28 = _ from harmonic_succ 27, harmonic27]
  norm_num

private theorem harmonic29 : harmonic 29 = (9227046511387/2329089562800) := by
  rw [show harmonic 29 = _ from harmonic_succ 28, harmonic28]
  norm_num

private theorem harmonic30 : harmonic 30 = (9304682830147/2329089562800) := by
  rw [show harmonic 30 = _ from harmonic_succ 29, harmonic29]
  norm_num

private theorem harmonic31 : harmonic 31 = (290774257297357/72201776446800) := by
  rw [show harmonic 31 = _ from harmonic_succ 30, harmonic30]
  norm_num

private theorem harmonic32 : harmonic 32 = (586061125622639/144403552893600) := by
  rw [show harmonic 32 = _ from harmonic_succ 31, harmonic31]
  norm_num

private theorem harmonic33 : harmonic 33 = (53676090078349/13127595717600) := by
  rw [show harmonic 33 = _ from harmonic_succ 32, harmonic32]
  norm_num

private theorem harmonic34 : harmonic 34 = (54062195834749/13127595717600) := by
  rw [show harmonic 34 = _ from harmonic_succ 33, harmonic33]
  norm_num

private theorem harmonic35 : harmonic 35 = (54437269998109/13127595717600) := by
  rw [show harmonic 35 = _ from harmonic_succ 34, harmonic34]
  norm_num

private theorem harmonic36 : harmonic 36 = (54801925434709/13127595717600) := by
  rw [show harmonic 36 = _ from harmonic_succ 35, harmonic35]
  norm_num

private theorem harmonic37 : harmonic 37 = (2040798836801833/485721041551200) := by
  rw [show harmonic 37 = _ from harmonic_succ 36, harmonic36]
  norm_num

private theorem harmonic38 : harmonic 38 = (2053580969474233/485721041551200) := by
  rw [show harmonic 38 = _ from harmonic_succ 37, harmonic37]
  norm_num

private theorem harmonic39 : harmonic 39 = (2066035355155033/485721041551200) := by
  rw [show harmonic 39 = _ from harmonic_succ 38, harmonic38]
  norm_num

private theorem harmonic40 : harmonic 40 = (2078178381193813/485721041551200) := by
  rw [show harmonic 40 = _ from harmonic_succ 39, harmonic39]
  norm_num

private theorem harmonic41 : harmonic 41 = (85691034670497533/19914562703599200) := by
  rw [show harmonic 41 = _ from harmonic_succ 40, harmonic40]
  norm_num

private theorem harmonic42 : harmonic 42 = (12309312989335019/2844937529085600) := by
  rw [show harmonic 42 = _ from harmonic_succ 41, harmonic41]
  norm_num

private theorem harmonic43 : harmonic 43 = (532145396070491417/122332313750680800) := by
  rw [show harmonic 43 = _ from harmonic_succ 42, harmonic42]
  norm_num

private theorem harmonic44 : harmonic 44 = (5884182435213075787/1345655451257488800) := by
  rw [show harmonic 44 = _ from harmonic_succ 43, harmonic43]
  norm_num

private theorem harmonic45 : harmonic 45 = (5914085889685464427/1345655451257488800) := by
  rw [show harmonic 45 = _ from harmonic_succ 44, harmonic44]
  norm_num

private theorem harmonic46 : harmonic 46 = (5943339269060627227/1345655451257488800) := by
  rw [show harmonic 46 = _ from harmonic_succ 45, harmonic45]
  norm_num

private theorem harmonic47 : harmonic 47 = (280682601097106968469/63245806209101973600) := by
  rw [show harmonic 47 = _ from harmonic_succ 46, harmonic46]
  norm_num

private theorem harmonic48 : harmonic 48 = (282000222059796592919/63245806209101973600) := by
  rw [show harmonic 48 = _ from harmonic_succ 47, harmonic47]
  norm_num

private theorem harmonic49 : harmonic 49 = (13881256687139135026631/3099044504245996706400) := by
  rw [show harmonic 49 = _ from harmonic_succ 48, harmonic48]
  norm_num

private theorem harmonic50 : harmonic 50 = (13943237577224054960759/3099044504245996706400) := by
  rw [show harmonic 50 = _ from harmonic_succ 49, harmonic49]
  norm_num

private theorem harmonic51 : harmonic 51 = (14004003155738682347159/3099044504245996706400) := by
  rw [show harmonic 51 = _ from harmonic_succ 50, harmonic50]
  norm_num

private theorem harmonic52 : harmonic 52 = (14063600165435720745359/3099044504245996706400) := by
  rw [show harmonic 52 = _ from harmonic_succ 51, harmonic51]
  norm_num

private theorem harmonic53 : harmonic 53 = (748469853272339196210427/164249358725037825439200) := by
  rw [show harmonic 53 = _ from harmonic_succ 52, harmonic52]
  norm_num

private theorem harmonic54 : harmonic 54 = (250503836021181200128409/54749786241679275146400) := by
  rw [show harmonic 54 = _ from harmonic_succ 53, harmonic53]
  norm_num

private theorem harmonic55 : harmonic 55 = (251499286680120823312889/54749786241679275146400) := by
  rw [show harmonic 55 = _ from harmonic_succ 54, harmonic54]
  norm_num

private theorem harmonic56 : harmonic 56 = (252476961434436524654789/54749786241679275146400) := by
  rw [show harmonic 56 = _ from harmonic_succ 55, harmonic55]
  norm_num

private theorem harmonic57 : harmonic 57 = (253437484000080020709989/54749786241679275146400) := by
  rw [show harmonic 57 = _ from harmonic_succ 56, harmonic56]
  norm_num

private theorem harmonic58 : harmonic 58 = (254381445831833111660789/54749786241679275146400) := by
  rw [show harmonic 58 = _ from harmonic_succ 57, harmonic57]
  norm_num

private theorem harmonic59 : harmonic 59 = (15063255090319832863132951/3230237388259077233637600) := by
  rw [show harmonic 59 = _ from harmonic_succ 58, harmonic58]
  norm_num

private theorem harmonic60 : harmonic 60 = (15117092380124150817026911/3230237388259077233637600) := by
  rw [show harmonic 60 = _ from harmonic_succ 59, harmonic59]
  norm_num

private theorem harmonic61 : harmonic 61 = (925372872575832277072279171/197044480683803711251893600) := by
  rw [show harmonic 61 = _ from harmonic_succ 60, harmonic60]
  norm_num

private theorem harmonic62 : harmonic 62 = (928551009361054917576341971/197044480683803711251893600) := by
  rw [show harmonic 62 = _ from harmonic_succ 61, harmonic61]
  norm_num

private theorem harmonic63 : harmonic 63 = (310559566510213034489743057/65681493561267903750631200) := by
  rw [show harmonic 63 = _ from harmonic_succ 62, harmonic62]
  norm_num

private theorem harmonic64 : harmonic 64 = (623171679694215690971693339/131362987122535807501262400) := by
  rw [show harmonic 64 = _ from harmonic_succ 63, harmonic63]
  norm_num

private theorem harmonic65 : harmonic 65 = (625192648726870088010174299/131362987122535807501262400) := by
  rw [show harmonic 65 = _ from harmonic_succ 64, harmonic64]
  norm_num

private theorem harmonic66 : harmonic 66 = (209060999005535159677640233/43787662374178602500420800) := by
  rw [show harmonic 66 = _ from harmonic_succ 65, harmonic65]
  norm_num

private theorem harmonic67 : harmonic 67 = (14050874595745034300902316411/2933773379069966367528193600) := by
  rw [show harmonic 67 = _ from harmonic_succ 66, harmonic66]
  norm_num

private theorem harmonic68 : harmonic 68 = (14094018321907827923954201611/2933773379069966367528193600) := by
  rw [show harmonic 68 = _ from harmonic_succ 67, harmonic67]
  norm_num

private theorem harmonic69 : harmonic 69 = (42409610330030873613929048033/8801320137209899102584580800) := by
  rw [show harmonic 69 = _ from harmonic_succ 68, harmonic68]
  norm_num

private theorem harmonic70 : harmonic 70 = (42535343474848157886823113473/8801320137209899102584580800) := by
  rw [show harmonic 70 = _ from harmonic_succ 69, harmonic69]
  norm_num

private theorem harmonic71 : harmonic 71 = (3028810706851429109067025637383/624893729741902836283505236800) := by
  rw [show harmonic 71 = _ from harmonic_succ 70, harmonic70]
  norm_num

private theorem harmonic72 : harmonic 72 = (9112469359293533278712889630349/1874681189225708508850515710400) := by
  rw [show harmonic 72 = _ from harmonic_succ 71, harmonic71]
  norm_num

private theorem harmonic73 : harmonic 73 = (667084944417653637854891458725877/136851726813476721146087646859200) := by
  rw [show harmonic 73 = _ from harmonic_succ 72, harmonic72]
  norm_num

private theorem harmonic74 : harmonic 74 = (668934292077295215167676426926677/136851726813476721146087646859200) := by
  rw [show harmonic 74 = _ from harmonic_succ 73, harmonic73]
  norm_num

private theorem harmonic75 : harmonic 75 = (670758981768141571449624262218133/136851726813476721146087646859200) := by
  rw [show harmonic 75 = _ from harmonic_succ 74, harmonic74]
  norm_num

private theorem harmonic76 : harmonic 76 = (672559662384108370412072783887333/136851726813476721146087646859200) := by
  rw [show harmonic 76 = _ from harmonic_succ 75, harmonic75]
  norm_num

private theorem harmonic77 : harmonic 77 = (61303359776139104182852056677903/12441066073952429195098876987200) := by
  rw [show harmonic 77 = _ from harmonic_succ 76, harmonic76]
  norm_num

private theorem harmonic78 : harmonic 78 = (61462860623241058403302042280303/12441066073952429195098876987200) := by
  rw [show harmonic 78 = _ from harmonic_succ 77, harmonic77]
  norm_num

private theorem harmonic79 : harmonic 79 = (4868007055309996043055960217131137/982844219842241906412811281988800) := by
  rw [show harmonic 79 = _ from harmonic_succ 78, harmonic78]
  norm_num

private theorem harmonic80 : harmonic 80 = (4880292608058024066886120358155997/982844219842241906412811281988800) := by
  rw [show harmonic 80 = _ from harmonic_succ 79, harmonic79]
  norm_num

private theorem harmonic81 : harmonic 81 = (44031838385838021258243173365847173/8845597978580177157715301537899200) := by
  rw [show harmonic 81 = _ from harmonic_succ 80, harmonic80]
  norm_num

private theorem harmonic82 : harmonic 82 = (44139711531918267321142140457772773/8845597978580177157715301537899200) := by
  rw [show harmonic 82 = _ from harmonic_succ 81, harmonic81]
  norm_num

private theorem harmonic83 : harmonic 83 = (3672441655127796364812512959533039359/734184632222154704090370027645633600) := by
  rw [show harmonic 83 = _ from harmonic_succ 82, harmonic82]
  norm_num

private theorem harmonic84 : harmonic 84 = (3681181948368536301765969745576439759/734184632222154704090370027645633600) := by
  rw [show harmonic 84 = _ from harmonic_succ 83, harmonic83]
  norm_num

private theorem harmonic85 : harmonic 85 = (3689819414629973415931738804725211919/734184632222154704090370027645633600) := by
  rw [show harmonic 85 = _ from harmonic_succ 84, harmonic84]
  norm_num

private theorem harmonic86 : harmonic 86 = (3698356445237207772956045432953649519/734184632222154704090370027645633600) := by
  rw [show harmonic 86 = _ from harmonic_succ 85, harmonic85]
  norm_num

private theorem harmonic87 : harmonic 87 = (3706795349055853229324900260857622319/734184632222154704090370027645633600) := by
  rw [show harmonic 87 = _ from harmonic_succ 86, harmonic86]
  norm_num

private theorem harmonic88 : harmonic 88 = (40866521918642154860585199122889549709/8076030954443701744994070304101969600) := by
  rw [show harmonic 88 = _ from harmonic_succ 87, harmonic87]
  norm_num

private theorem harmonic89 : harmonic 89 = (3645196481713595484337076792241271893701/718766754945489455304472257065075294400) := by
  rw [show harmonic 89 = _ from harmonic_succ 88, harmonic88]
  norm_num

private theorem harmonic90 : harmonic 90 = (3653182778990767589396015372875328285861/718766754945489455304472257065075294400) := by
  rw [show harmonic 90 = _ from harmonic_succ 89, harmonic89]
  norm_num

private theorem harmonic91 : harmonic 91 = (3661081314759399341652108474601318124261/718766754945489455304472257065075294400) := by
  rw [show harmonic 91 = _ from harmonic_succ 90, harmonic90]
  norm_num

private theorem harmonic92 : harmonic 92 = (3668893996878372053122809260004199377461/718766754945489455304472257065075294400) := by
  rw [show harmonic 92 = _ from harmonic_succ 91, harmonic91]
  norm_num

private theorem harmonic93 : harmonic 93 = (3676622671662732154792749821908124918261/718766754945489455304472257065075294400) := by
  rw [show harmonic 93 = _ from harmonic_succ 92, harmonic92]
  norm_num

private theorem harmonic94 : harmonic 94 = (3684269126502577787295988888472646995861/718766754945489455304472257065075294400) := by
  rw [show harmonic 94 = _ from harmonic_succ 93, harmonic93]
  norm_num

private theorem harmonic95 : harmonic 95 = (3691835092344109255246562280652279367381/718766754945489455304472257065075294400) := by
  rw [show harmonic 95 = _ from harmonic_succ 94, harmonic94]
  norm_num

private theorem harmonic96 : harmonic 96 = (3699322246041458103739317199996707235031/718766754945489455304472257065075294400) := by
  rw [show harmonic 96 = _ from harmonic_succ 95, harmonic95]
  norm_num

private theorem harmonic97 : harmonic 97 = (359553024620966925518018240656745677092407/69720375229712477164533808935312303556800) := by
  rw [show harmonic 97 = _ from harmonic_succ 96, harmonic96]
  norm_num

private theorem harmonic98 : harmonic 98 = (360264457021270114060513483605065190394007/69720375229712477164533808935312303556800) := by
  rw [show harmonic 98 = _ from harmonic_succ 97, harmonic97]
  norm_num

private theorem harmonic99 : harmonic 99 = (360968703235711654233892612988250163157207/69720375229712477164533808935312303556800) := by
  rw [show harmonic 99 = _ from harmonic_succ 98, harmonic98]
  norm_num

private theorem harmonic100 : harmonic 100 = (14466636279520351160221518043104131447711/2788815009188499086581352357412492142272) := by
  rw [show harmonic 100 = _ from harmonic_succ 99, harmonic99]
  norm_num

private theorem harmonic101 : harmonic 101 = (1463919079240743966268954674710929768361083/281670315928038407744716588098661706369472) := by
  rw [show harmonic 101 = _ from harmonic_succ 100, harmonic100]
  norm_num

private theorem harmonic102 : harmonic 102 = (1466680552926312970266451896162877432149019/281670315928038407744716588098661706369472) := by
  rw [show harmonic 102 = _ from harmonic_succ 101, harmonic101]
  norm_num

private theorem harmonic103 : harmonic 103 = (151349767267338274345189261892875037217718429/29012042540587955997705808574162155756055616) := by
  rw [show harmonic 103 = _ from harmonic_succ 102, harmonic102]
  norm_num

private theorem harmonic104 : harmonic 104 = (151628729214843927768244125436857365638449733/29012042540587955997705808574162155756055616) := by
  rw [show harmonic 104 = _ from harmonic_succ 103, harmonic103]
  norm_num

private theorem harmonic105 : harmonic 105 = (759525171909485731983968522830675502275870361/145060212702939779988529042870810778780278080) := by
  rw [show harmonic 105 = _ from harmonic_succ 104, harmonic104]
  norm_num

private theorem harmonic106 : harmonic 106 = (760893664482154975191407476065305792641722041/145060212702939779988529042870810778780278080) := by
  rw [show harmonic 106 = _ from harmonic_succ 105, harmonic105]
  norm_num

private theorem harmonic107 : harmonic 107 = (81560682312293522125469128981858530591444536467/15521442759214556458772607587176753329489754560) := by
  rw [show harmonic 107 = _ from harmonic_succ 106, harmonic106]
  norm_num

private theorem harmonic108 : harmonic 108 = (81704399374878842092679986459517574603754626787/15521442759214556458772607587176753329489754560) := by
  rw [show harmonic 108 = _ from harmonic_succ 107, harmonic107]
  norm_num

private theorem harmonic109 : harmonic 109 = (8921300974621008344560891131674592385138744074343/1691837260754386654006214227002266112914383247040) := by
  rw [show harmonic 109 = _ from harmonic_succ 108, harmonic108]
  norm_num

private theorem harmonic110 : harmonic 110 = (812425573941376284756780362571245808659649778037/153803387341307877636928566091115101174034840640) := by
  rw [show harmonic 110 = _ from harmonic_succ 109, harmonic109]
  norm_num

private theorem harmonic111 : harmonic 111 = (813811190043550229600356295599093692454010452277/153803387341307877636928566091115101174034840640) := by
  rw [show harmonic 111 = _ from harmonic_succ 110, harmonic110]
  norm_num

private theorem harmonic112 : harmonic 112 = (815184434573383335650686014939192934428778620497/153803387341307877636928566091115101174034840640) := by
  rw [show harmonic 112 = _ from harmonic_succ 111, harmonic111]
  norm_num

private theorem harmonic113 : harmonic 113 = (92269644494133624806164448254219916691626018956801/17379782769567790172972927968296006432665936992320) := by
  rw [show harmonic 113 = _ from harmonic_succ 112, harmonic112]
  norm_num

private theorem harmonic114 : harmonic 114 = (92422098728954394895401052885520758853316071035681/17379782769567790172972927968296006432665936992320) := by
  rw [show harmonic 114 = _ from harmonic_succ 113, harmonic113]
  norm_num

private theorem harmonic115 : harmonic 115 = (92573227274776723505600817476549419778817513966049/17379782769567790172972927968296006432665936992320) := by
  rw [show harmonic 115 = _ from harmonic_succ 114, harmonic114]
  norm_num

private theorem harmonic116 : harmonic 116 = (92723052988307480317436790993517488799788772043569/17379782769567790172972927968296006432665936992320) := by
  rw [show harmonic 116 = _ from harmonic_succ 115, harmonic115]
  norm_num

private theorem harmonic117 : harmonic 117 = (92871598140184128096692969865041386290666258684529/17379782769567790172972927968296006432665936992320) := by
  rw [show harmonic 117 = _ from harmonic_succ 116, harmonic116]
  norm_num

private theorem harmonic118 : harmonic 118 = (93018884434841482250701215017315081260434614082769/17379782769567790172972927968296006432665936992320) := by
  rw [show harmonic 118 = _ from harmonic_succ 117, harmonic117]
  norm_num

private theorem harmonic119 : harmonic 119 = (93164933029543732588289222815367988877515840444049/17379782769567790172972927968296006432665936992320) := by
  rw [show harmonic 119 = _ from harmonic_succ 118, harmonic118]
  norm_num

private theorem harmonic120 : harmonic 120 = (18661952910524692834612799443020757786224277983797/3475956553913558034594585593659201286533187398464) := by
  rw [show harmonic 120 = _ from harmonic_succ 119, harmonic119]
  norm_num

private theorem harmonic121 : harmonic 121 = (2261572258727401391022743318199170893419670823437901/420590743023540522185944856832763355670515675214144) := by
  rw [show harmonic 121 = _ from harmonic_succ 120, harmonic120]
  norm_num

private theorem harmonic122 : harmonic 122 = (2265019723834151723171808439976488625843199640447853/420590743023540522185944856832763355670515675214144) := by
  rw [show harmonic 122 = _ from harmonic_succ 121, harmonic121]
  norm_num

private theorem harmonic123 : harmonic 123 = (2268439160769302459124539698975128978328325784148781/420590743023540522185944856832763355670515675214144) := by
  rw [show harmonic 123 = _ from harmonic_succ 122, harmonic122]
  norm_num

private theorem harmonic124 : harmonic 124 = (2271831021600137463335716673627006102164378329916637/420590743023540522185944856832763355670515675214144) := by
  rw [show harmonic 124 = _ from harmonic_succ 123, harmonic123]
  norm_num

private theorem harmonic125 : harmonic 125 = (284399468443040723439150529060208526126217806914793769/52573842877942565273243107104095419458814459401768000) := by
  rw [show harmonic 125 = _ from harmonic_succ 124, harmonic124]
  norm_num

private theorem harmonic126 : harmonic 126 = (284816721164294235861954045783256902471129032783061769/52573842877942565273243107104095419458814459401768000) := by
  rw [show harmonic 126 = _ from harmonic_succ 125, harmonic125]
  norm_num

private theorem harmonic127 : harmonic 127 = (36224297430743310519741406921577722033292201622850612663/6676878045498705789701874602220118271269436344024536000) := by
  rw [show harmonic 127 = _ from harmonic_succ 126, harmonic126]
  norm_num

private theorem harmonic128 : harmonic 128 = (72552921080947538317446905633815133414572988188576608701/13353756090997411579403749204440236542538872688049072000) := by
  rw [show harmonic 128 = _ from harmonic_succ 127, harmonic127]
  norm_num

private theorem harmonic129 : harmonic 129 = (72656438570025037632015926945477460829631429062127376701/13353756090997411579403749204440236542538872688049072000) := by
  rw [show harmonic 129 = _ from harmonic_succ 128, harmonic128]
  norm_num

private theorem harmonic130 : harmonic 130 = (72759159770725017721088263477819308803035574236650831101/13353756090997411579403749204440236542538872688049072000) := by
  rw [show harmonic 130 = _ from harmonic_succ 129, harmonic129]
  norm_num

private theorem harmonic131 : harmonic 131 = (9544803686055974733041966264798769689740199097689307946231/1749342047920660916901891145781670987072592322134428432000) := by
  rw [show harmonic 131 = _ from harmonic_succ 130, harmonic130]
  norm_num

private theorem harmonic132 : harmonic 132 = (9558056277328100952109404834084994469945294494069114222231/1749342047920660916901891145781670987072592322134428432000) := by
  rw [show harmonic 132 = _ from harmonic_succ 131, harmonic131]
  norm_num

private theorem harmonic133 : harmonic 133 = (9571209225056827725920697248714931845787945564160350526231/1749342047920660916901891145781670987072592322134428432000) := by
  rw [show harmonic 133 = _ from harmonic_succ 132, harmonic132]
  norm_num

private theorem harmonic134 : harmonic 134 = (9584264016459220717837875540847630883004905208355383574231/1749342047920660916901891145781670987072592322134428432000) := by
  rw [show harmonic 134 = _ from harmonic_succ 133, harmonic133]
  norm_num

private theorem harmonic135 : harmonic 135 = (9597222105703077465370482141927495112538776262593416377431/1749342047920660916901891145781670987072592322134428432000) := by
  rw [show harmonic 135 = _ from harmonic_succ 134, harmonic134]
  norm_num

private theorem harmonic136 : harmonic 136 = (9610084914878964677994760753293536810973133559079698939431/1749342047920660916901891145781670987072592322134428432000) := by
  rw [show harmonic 136 = _ from harmonic_succ 135, harmonic135]
  norm_num

private theorem harmonic137 : harmonic 137 = (1318330975386338821802184114346996214090391889916053183134047/239659860565130545615559086972088925228945148132416695184000) := by
  rw [show harmonic 137 = _ from harmonic_succ 136, harmonic136]
  norm_num

private theorem harmonic138 : harmonic 138 = (1320067641042607883726934542513460626592050912728606927302047/239659860565130545615559086972088925228945148132416695184000) := by
  rw [show harmonic 138 = _ from harmonic_succ 137, harmonic137]
  norm_num

private theorem harmonic139 : harmonic 139 = (183729061965487626383659460496343116021524022017408779590168533/33312720618553145840562713089120360606823375590405920630576000) := by
  rw [show harmonic 139 = _ from harmonic_succ 138, harmonic138]
  norm_num

private theorem harmonic140 : harmonic 140 = (183967009969905863139663479875551118597287046128768821880386933/33312720618553145840562713089120360606823375590405920630576000) := by
  rw [show harmonic 140 = _ from harmonic_succ 139, harmonic139]
  norm_num

private theorem harmonic141 : harmonic 141 = (184203270399824679776830591315899489949108488508842622735922933/33312720618553145840562713089120360606823375590405920630576000) := by
  rw [show harmonic 141 = _ from harmonic_succ 140, harmonic140]
  norm_num

private theorem harmonic142 : harmonic 142 = (184437867023898997705285258309484844601269216505958157388250933/33312720618553145840562713089120360606823375590405920630576000) := by
  rw [show harmonic 142 = _ from harmonic_succ 141, harmonic141]
  norm_num

private theorem harmonic143 : harmonic 143 = (184670823112140628095778703855562609360757491859737219770282933/33312720618553145840562713089120360606823375590405920630576000) := by
  rw [show harmonic 143 = _ from harmonic_succ 142, harmonic142]
  norm_num

private theorem harmonic144 : harmonic 144 = (184902161449769469386338167140903722976082654190226149774661933/33312720618553145840562713089120360606823375590405920630576000) := by
  rw [show harmonic 144 = _ from harmonic_succ 143, harmonic143]
  norm_num

private theorem harmonic145 : harmonic 145 = (185131904350587077288686875507035587531991780918435845779010733/33312720618553145840562713089120360606823375590405920630576000) := by
  rw [show harmonic 145 = _ from harmonic_succ 144, harmonic144]
  norm_num

private theorem harmonic146 : harmonic 146 = (185360073669892235821841414637782987262175502669055064413466733/33312720618553145840562713089120360606823375590405920630576000) := by
  rw [show harmonic 146 = _ from harmonic_succ 145, harmonic145]
  norm_num

private theorem harmonic147 : harmonic 147 = (185586690816957223208511909284647751620045049441778914213674733/33312720618553145840562713089120360606823375590405920630576000) := by
  rw [show harmonic 147 = _ from harmonic_succ 146, harmonic146]
  norm_num

private theorem harmonic148 : harmonic 148 = (185811776767082582302029224913628294597118180357930305569286733/33312720618553145840562713089120360606823375590405920630576000) := by
  rw [show harmonic 148 = _ from harmonic_succ 147, harmonic147]
  norm_num

private theorem harmonic149 : harmonic 149 = (27719267458913857908842917225219736255577432248922021450454299217/4963595372164418730243844250278933730416682962970482173955824000) := by
  rw [show harmonic 149 = _ from harmonic_succ 148, harmonic148]
  norm_num

private theorem harmonic150 : harmonic 150 = (27752358094728287367044542853554929147113543468675157998280671377/4963595372164418730243844250278933730416682962970482173955824000) := by
  rw [show harmonic 150 = _ from harmonic_succ 149, harmonic149]
  norm_num

private theorem harmonic151 : harmonic 151 = (4195569667676135811153969815137073234944561746732919339914337201927/749502901196827228266820481792118993292919127408542808267329424000) := by
  rw [show harmonic 151 = _ from harmonic_succ 150, harmonic150]
  norm_num

private theorem harmonic152 : harmonic 152 = (4200500607815588621866251528833074017795173056781659753126622263927/749502901196827228266820481792118993292919127408542808267329424000) := by
  rw [show harmonic 152 = _ from harmonic_succ 151, harmonic151]
  norm_num

private theorem harmonic153 : harmonic 153 = (4205399319588116904403943165968970220365715011862761340108761671927/749502901196827228266820481792118993292919127408542808267329424000) := by
  rw [show harmonic 153 = _ from harmonic_succ 152, harmonic152]
  norm_num

private theorem harmonic154 : harmonic 154 = (4210266221543940457834247195071516447594889811391388241461146927927/749502901196827228266820481792118993292919127408542808267329424000) := by
  rw [show harmonic 154 = _ from harmonic_succ 153, harmonic153]
  norm_num

private theorem harmonic155 : harmonic 155 = (4215101724132307085113387972373401086261295741245636904740290988727/749502901196827228266820481792118993292919127408542808267329424000) := by
  rw [show harmonic 155 = _ from harmonic_succ 154, harmonic154]
  norm_num

private theorem harmonic156 : harmonic 156 = (324608171531477678750471077007910595882670145346019674530450060979/57654069322832863712832344753239922560993779031426369866717648000) := by
  rw [show harmonic 156 = _ from harmonic_succ 155, harmonic155]
  norm_num

private theorem harmonic157 : harmonic 157 = (51021136999764828427536791434995203476140206598356515271147377221703/9051688883684759602914678126258667842076023307933940069074670736000) := by
  rw [show harmonic 157 = _ from harmonic_succ 156, harmonic156]
  norm_num

private theorem harmonic158 : harmonic 158 = (51078426169914731969327390663642410234634358644609261727280761213703/9051688883684759602914678126258667842076023307933940069074670736000) := by
  rw [show harmonic 158 = _ from harmonic_succ 157, harmonic157]
  norm_num

private theorem harmonic159 : harmonic 159 = (51135355030818409702679055305945923868861251872961047513878715117703/9051688883684759602914678126258667842076023307933940069074670736000) := by
  rw [show harmonic 159 = _ from harmonic_succ 158, harmonic158]
  norm_num

private theorem harmonic160 : harmonic 160 = (51191928086341439450197272044235040542874227018635634639310431809803/9051688883684759602914678126258667842076023307933940069074670736000) := by
  rw [show harmonic 160 = _ from harmonic_succ 159, harmonic159]
  norm_num

private theorem harmonic161 : harmonic 161 = (51248149756426437957047673771727330405247370020548267807441330385803/9051688883684759602914678126258667842076023307933940069074670736000) := by
  rw [show harmonic 161 = _ from harmonic_succ 160, harmonic160]
  norm_num

private theorem harmonic162 : harmonic 162 = (17101341459721744256470448208119518916650514334643525359824218504601/3017229627894919867638226042086222614025341102644646689691556912000) := by
  rw [show harmonic 162 = _ from harmonic_succ 161, harmonic161]
  norm_num

private theorem harmonic163 : harmonic 163 = (2790535887562539233672321283965567806028059177649539280341039173161963/491808429346871938425030844860054286086130599731077410419723776656000) := by
  rw [show harmonic 163 = _ from harmonic_succ 162, harmonic162]
  norm_num

private theorem harmonic164 : harmonic 164 = (2793534719448800647931010496434226673626145339843021459672866757165963/491808429346871938425030844860054286086130599731077410419723776656000) := by
  rw [show harmonic 164 = _ from harmonic_succ 163, harmonic163]
  norm_num

private theorem harmonic165 : harmonic 165 = (2796515376596357447557828865190954275360000676811088595493592355812363/491808429346871938425030844860054286086130599731077410419723776656000) := by
  rw [show harmonic 165 = _ from harmonic_succ 164, harmonic164]
  norm_num

private theorem harmonic166 : harmonic 166 = (2799478077977965109837497725702159421661724355122721591941903944828363/491808429346871938425030844860054286086130599731077410419723776656000) := by
  rw [show harmonic 166 = _ from harmonic_succ 165, harmonic165]
  norm_num

private theorem harmonic167 : harmonic 167 = (468004647451667045281287151037120677703594097905225583264717682562992621/82132007700927613716980151091629065776383810155089927540093870701552000) := by
  rw [show harmonic 167 = _ from harmonic_succ 166, harmonic166]
  norm_num

private theorem harmonic168 : harmonic 168 = (468493528449886852505792985269808945952263049156148737595313479412406621/82132007700927613716980151091629065776383810155089927540093870701552000) := by
  rw [show harmonic 168 = _ from harmonic_succ 167, harmonic167]
  norm_num

private theorem harmonic169 : harmonic 169 = (79257538315731805687195994661689340931708839117544226581148071891398270949/13880309301456766718169645534485312116208863916210197754275864148562288000) := by
  rw [show harmonic 169 = _ from harmonic_succ 168, harmonic168]
  norm_num

private theorem harmonic170 : harmonic 170 = (79339187193975669020832286694245136885333597140580757156173224033448637349/13880309301456766718169645534485312116208863916210197754275864148562288000) := by
  rw [show harmonic 170 = _ from harmonic_succ 169, harmonic169]
  norm_num

private theorem harmonic171 : harmonic 171 = (79420358593399392802809886960528676722270491081611226148888287566481165349/13880309301456766718169645534485312116208863916210197754275864148562288000) := by
  rw [show harmonic 171 = _ from harmonic_succ 170, harmonic170]
  norm_num

private theorem harmonic172 : harmonic 172 = (79501058066082280981403896527589637839225193778798494740482914683623969349/13880309301456766718169645534485312116208863916210197754275864148562288000) := by
  rw [show harmonic 172 = _ from harmonic_succ 171, harmonic171]
  norm_num

private theorem harmonic173 : harmonic 173 = (13767563354733691376501043744807492658302167387648349787857820104415508985377/2401293509152020642243348677465958996104133457504364211489724497701275824000) := by
  rw [show harmonic 173 = _ from harmonic_succ 172, harmonic172]
  norm_num

private theorem harmonic174 : harmonic 174 = (13781363892142611035364511265942354491613110683381133490222703578540228961377/2401293509152020642243348677465958996104133457504364211489724497701275824000) := by
  rw [show harmonic 174 = _ from harmonic_succ 173, harmonic173]
  norm_num

private theorem harmonic175 : harmonic 175 = (13795085569337765439034473258385017114447991445995444142859787718527093394657/2401293509152020642243348677465958996104133457504364211489724497701275824000) := by
  rw [show harmonic 175 = _ from harmonic_succ 174, harmonic174]
  norm_num

private theorem harmonic176 : harmonic 176 = (13808729282457947374501765012234255517834946749731264394061433880445850643657/2401293509152020642243348677465958996104133457504364211489724497701275824000) := by
  rw [show harmonic 176 = _ from harmonic_succ 175, harmonic175]
  norm_num

private theorem harmonic177 : harmonic 177 = (13822295912453156530672631388943102743801636769265187355708268482127778755657/2401293509152020642243348677465958996104133457504364211489724497701275824000) := by
  rw [show harmonic 177 = _ from harmonic_succ 176, harmonic176]
  norm_num

private theorem harmonic178 : harmonic 178 = (13835786325425920691584110875895158693217952125768020862514390529867673563657/2401293509152020642243348677465958996104133457504364211489724497701275824000) := by
  rw [show harmonic 178 = _ from harmonic_succ 177, harmonic177]
  norm_num

private theorem harmonic179 : harmonic 179 = (2479007045760391824435799195462699365082117563969980098601565629344014843718603/429831538138211694961559413266406660302639888893281193856660685088528372496000) := by
  rw [show harmonic 179 = _ from harmonic_succ 178, harmonic178]
  norm_num

private theorem harmonic180 : harmonic 180 = (2481394998750048556074474525536401624306021118908276105234102633150062223565803/429831538138211694961559413266406660302639888893281193856660685088528372496000) := by
  rw [show harmonic 180 = _ from harmonic_succ 179, harmonic179]
  norm_num

private theorem harmonic181 : harmonic 181 = (449562326311897000344441448535355100659692462411291256241229237285249790837906343/77799508403016316788042253801219605514777819889683896088055584001023635421776000) := by
  rw [show harmonic 181 = _ from harmonic_succ 180, harmonic180]
  norm_num

private theorem harmonic182 : harmonic 182 = (449989796138287199887232889490306856733949483399696112813141630603936733889674343/77799508403016316788042253801219605514777819889683896088055584001023635421776000) := by
  rw [show harmonic 182 = _ from harmonic_succ 181, harmonic181]
  norm_num

private theorem harmonic183 : harmonic 183 = (450414930063986742601921644975559422884303460557563237928376907019242873973946343/77799508403016316788042253801219605514777819889683896088055584001023635421776000) := by
  rw [show harmonic 183 = _ from harmonic_succ 182, harmonic182]
  norm_num

private theorem harmonic184 : harmonic 184 = (450837753479220526932291439833174746827318557404789780841898948236639741557760343/77799508403016316788042253801219605514777819889683896088055584001023635421776000) := by
  rw [show harmonic 184 = _ from harmonic_succ 183, harmonic183]
  norm_num

private theorem harmonic185 : harmonic 185 = (451258291362480074590605181745613771721993032106896180280212762204212842289769943/77799508403016316788042253801219605514777819889683896088055584001023635421776000) := by
  rw [show harmonic 185 = _ from harmonic_succ 184, harmonic184]
  norm_num

private theorem harmonic186 : harmonic 186 = (451676568289378011777637666981104199708631622536410609829073276096691463985585943/77799508403016316788042253801219605514777819889683896088055584001023635421776000) := by
  rw [show harmonic 186 = _ from harmonic_succ 185, harmonic185]
  norm_num

private theorem harmonic187 : harmonic 187 = (452092608441265799567948053365067940914593001252398224246656461037873408560033943/77799508403016316788042253801219605514777819889683896088055584001023635421776000) := by
  rw [show harmonic 187 = _ from harmonic_succ 186, harmonic186]
  norm_num

private theorem harmonic188 : harmonic 188 = (452506435613622269338097214289542513284352457741173138587550373718729917259085943/77799508403016316788042253801219605514777819889683896088055584001023635421776000) := by
  rw [show harmonic 188 = _ from harmonic_succ 187, harmonic187]
  norm_num

private theorem harmonic189 : harmonic 189 = (150972691074740079756064225316622142180348134626051864354735584156686028214089981/25933169467672105596014084600406535171592606629894632029351861333674545140592000) := by
  rw [show harmonic 189 = _ from harmonic_succ 188, harmonic188]
  norm_num

private theorem harmonic190 : harmonic 190 = (151109181440359406627622194182940071312830200976735520312784804479494841609566781/25933169467672105596014084600406535171592606629894632029351861333674545140592000) := by
  rw [show harmonic 190 = _ from harmonic_succ 189, harmonic189]
  norm_num

private theorem harmonic191 : harmonic 191 = (28887786824576318771471853173541960155922160993186379011771249516917189292567847171/4953235368325372168838690158677648217774187866309874717606205514731838121853072000) := by
  rw [show harmonic 191 = _ from harmonic_succ 190, harmonic190]
  norm_num

private theorem harmonic192 : harmonic 192 = (28913584925453013418184554684785072907056401554990076275925448503973084282785831921/4953235368325372168838690158677648217774187866309874717606205514731838121853072000) := by
  rw [show harmonic 192 = _ from harmonic_succ 191, harmonic191]
  norm_num

private theorem harmonic193 : harmonic 193 = (5585275125980756961878457744322196719279659687979394595971217766781537104699518632753/955974426086796828585867200624786106030418258197805820497997664343244757517642896000) := by
  rw [show harmonic 193 = _ from harmonic_succ 192, harmonic192]
  norm_num

private theorem harmonic194 : harmonic 194 = (5590202829208008491922714791748097678589094833640208028035640435154440428191877616753/955974426086796828585867200624786106030418258197805820497997664343244757517642896000) := by
  rw [show harmonic 194 = _ from harmonic_succ 193, harmonic193]
  norm_num

private theorem harmonic195 : harmonic 195 = (5595105262162299757710334623546173504773866209323273698909989141125431426948378349553/955974426086796828585867200624786106030418258197805820497997664343244757517642896000) := by
  rw [show harmonic 195 = _ from harmonic_succ 194, harmonic194]
  norm_num

private theorem harmonic196 : harmonic 196 = (5599982682703558925203119660284055066539327526967140055137019741453713287956121425553/955974426086796828585867200624786106030418258197805820497997664343244757517642896000) := by
  rw [show harmonic 196 = _ from harmonic_succ 195, harmonic195]
  norm_num

private theorem harmonic197 : harmonic 197 = (1104152562918687905093600440276583634214277941070724396682490886730724762484873563729941/188326961939098975231415838523082862887992396864967746638105539875619217230975650512000) := by
  rw [show harmonic 197 = _ from harmonic_succ 196, harmonic196]
  norm_num

private theorem harmonic198 : harmonic 198 = (368367903063702532295899500022368084911304755435805384326214311637304919510498217624647/62775653979699658410471946174360954295997465621655915546035179958539739076991883504000) := by
  rw [show harmonic 198 = _ from harmonic_succ 197, harmonic197]
  norm_num

private theorem harmonic199 : harmonic 199 = (73367988363656503585294472450625609851645643797346927396462683195782218721666137190808753/12492355141960232023683917288697829904903495658709527193661000811749408076321384817296000) := by
  rw [show harmonic 199 = _ from harmonic_succ 198, harmonic198]
  norm_num

private theorem harmonic200 : harmonic 200 = (73430450139366304745412892037069099001170161275640475032430988199840965762047744114895233/12492355141960232023683917288697829904903495658709527193661000811749408076321384817296000) := by
  rw [show harmonic 200 = _ from harmonic_succ 199, harmonic199]
  norm_num

private theorem harmonic201 : harmonic 201 = (73492601159973072068913807048455655368856248318718631884140744422784992667900089312991233/12492355141960232023683917288697829904903495658709527193661000811749408076321384817296000) := by
  rw [show harmonic 201 = _ from harmonic_succ 200, harmonic200]
  norm_num

private theorem harmonic202 : harmonic 202 = (73554444502260003910615212579587822843632998297227094890049957298090682806891779336839233/12492355141960232023683917288697829904903495658709527193661000811749408076321384817296000) := by
  rw [show harmonic 202 = _ from harmonic_succ 201, harmonic201]
  norm_num

private theorem harmonic203 : harmonic 203 = (73615983197540596186593951088399142202770453940866058078196070602582059201356416700471233/12492355141960232023683917288697829904903495658709527193661000811749408076321384817296000) := by
  rw [show harmonic 203 = _ from harmonic_succ 202, harmonic202]
  norm_num

private theorem harmonic204 : harmonic 204 = (73677220232550205167102205584912366859167039703898947917380683351659262182122697998595233/12492355141960232023683917288697829904903495658709527193661000811749408076321384817296000) := by
  rw [show harmonic 204 = _ from harmonic_succ 203, harmonic203]
  norm_num

private theorem harmonic205 : harmonic 205 = (73738158550315864835510419815588941639190959194917043171983907745862917831275485241606433/12492355141960232023683917288697829904903495658709527193661000811749408076321384817296000) := by
  rw [show harmonic 205 = _ from harmonic_succ 204, harmonic204]
  norm_num

private theorem harmonic206 : harmonic 206 = (73798801051004992175431215530582620425137092668988448643797796099318012045238210410622433/12492355141960232023683917288697829904903495658709527193661000811749408076321384817296000) := by
  rw [show harmonic 206 = _ from harmonic_succ 205, harmonic205]
  norm_num

private theorem harmonic207 : harmonic 207 = (221577451778260776990405007711873916781279444610714759368982678164790984078849723765451299/37477065425880696071051751866093489714710486976128581580983002435248224228964154451888000) := by
  rw [show harmonic 207 = _ from harmonic_succ 206, harmonic206]
  norm_num

private theorem harmonic208 : harmonic 208 = (221757629977423664952285064211230135481830937336561531395814327214960446695335128354162299/37477065425880696071051751866093489714710486976128581580983002435248224228964154451888000) := by
  rw [show harmonic 208 = _ from harmonic_succ 207, harmonic207]
  norm_num

private theorem harmonic209 : harmonic 209 = (221936946079939840531572393167527233518743427704868366714383623877330055423703377896994299/37477065425880696071051751866093489714710486976128581580983002435248224228964154451888000) := by
  rw [show harmonic 209 = _ from harmonic_succ 208, harmonic208]
  norm_num

private theorem harmonic210 : harmonic 210 = (222115408296253558131910734843080059660242049071421359960007352460355046967650826251527099/37477065425880696071051751866093489714710486976128581580983002435248224228964154451888000) := by
  rw [show harmonic 210 = _ from harmonic_succ 209, harmonic209]
  norm_num

private theorem harmonic211 : harmonic 211 = (46903828215935381461904216803755986078025782841046035533142534371570163134403288493524105889/7907660804860826870991919643745726329803912751963130713587413513837375312311436589348368000) := by
  rw [show harmonic 211 = _ from harmonic_succ 210, harmonic210]
  norm_num

private theorem harmonic212 : harmonic 212 = (46941128502750762720729650386981201768260706957800578602546248586258075282102870741587069889/7907660804860826870991919643745726329803912751963130713587413513837375312311436589348368000) := by
  rw [show harmonic 212 = _ from harmonic_succ 211, harmonic211]
  norm_num

private theorem harmonic213 : harmonic 213 = (46978253670848700875053556113008177009245701853349701281952762264726795353991656828861005889/7907660804860826870991919643745726329803912751963130713587413513837375312311436589348368000) := by
  rw [show harmonic 213 = _ from harmonic_succ 212, harmonic212]
  norm_num

private theorem harmonic214 : harmonic 214 = (47015205356852723430525480971156521524805533221349528995567656720398932621806196252175717889/7907660804860826870991919643745726329803912751963130713587413513837375312311436589348368000) := by
  rw [show harmonic 214 = _ from harmonic_succ 213, harmonic213]
  norm_num

private theorem harmonic215 : harmonic 215 = (47051985174549750532251024783453013275176714210893543557026202829765618088375086654916873089/7907660804860826870991919643745726329803912751963130713587413513837375312311436589348368000) := by
  rw [show harmonic 215 = _ from harmonic_succ 214, harmonic214]
  norm_num

private theorem harmonic216 : harmonic 216 = (141265784145938985303294628789855508246777419198680118597656211454766817811129585472936013267/23722982414582480612975758931237178989411738255889392140762240541512125936934309768045104000) := by
  rw [show harmonic 216 = _ from harmonic_succ 215, harmonic215]
  norm_num

private theorem harmonic217 : harmonic 217 = (141375106645545356181695438738847384647650284351933065105217327770626320695631586900438525267/23722982414582480612975758931237178989411738255889392140762240541512125936934309768045104000) := by
  rw [show harmonic 217 = _ from harmonic_succ 216, harmonic216]
  norm_num

private theorem harmonic218 : harmonic 218 = (141483927665795734533131107357798013909069604252189438463661191259348853383415689238824053267/23722982414582480612975758931237178989411738255889392140762240541512125936934309768045104000) := by
  rw [show harmonic 218 = _ from harmonic_succ 217, harmonic217]
  norm_num

private theorem harmonic219 : harmonic 219 = (141592251786410266408076202147438366324546370180298522446039101033511009209611736315390469267/23722982414582480612975758931237178989411738255889392140762240541512125936934309768045104000) := by
  rw [show harmonic 219 = _ from harmonic_succ 218, harmonic218]
  norm_num

private theorem harmonic220 : harmonic 220 = (141700083524658368592680637415307626229043696263279837864860747581426973418415983177972492467/23722982414582480612975758931237178989411738255889392140762240541512125936934309768045104000) := by
  rw [show harmonic 220 = _ from harmonic_succ 219, harmonic219]
  norm_num

private theorem harmonic221 : harmonic 221 = (141807427336489058550205414605041731111348726753125491222963744144963227381931523041176316467/23722982414582480612975758931237178989411738255889392140762240541512125936934309768045104000) := by
  rw [show harmonic 221 = _ from harmonic_succ 220, harmonic220]
  norm_num

private theorem harmonic222 : harmonic 222 = (141914287617635826480894494600227484169859590438962830827201411895150218940206001914005348467/23722982414582480612975758931237178989411738255889392140762240541512125936934309768045104000) := by
  rw [show harmonic 222 = _ from harmonic_succ 221, harmonic221]
  norm_num

private theorem harmonic223 : harmonic 223 = (31670609121147371785852448054781966148868100406144600666606677093160010949602872736591237812141/5290225078451893176693594241665890914638817631063334447389979640757204083936351078274058192000) := by
  rw [show harmonic 223 = _ from harmonic_succ 222, harmonic222]
  norm_num

private theorem harmonic224 : harmonic 224 = (31694226197390460594676973029075117447594166556283276266818239502270534182120445732476389857641/5290225078451893176693594241665890914638817631063334447389979640757204083936351078274058192000) := by
  rw [show harmonic 224 = _ from harmonic_succ 223, harmonic223]
  norm_num

private theorem harmonic225 : harmonic 225 = (31717738308850246786573389003482521407214783523532446642139972745118343978049051737268719005161/5290225078451893176693594241665890914638817631063334447389979640757204083936351078274058192000) := by
  rw [show harmonic 225 = _ from harmonic_succ 224, harmonic224]
  norm_num

private theorem harmonic226 : harmonic 226 = (31741146384418617995319820836410246588253008380307063166243468230254437801429301078323028997161/5290225078451893176693594241665890914638817631063334447389979640757204083936351078274058192000) := by
  rw [show harmonic 226 = _ from harmonic_succ 225, harmonic225]
  norm_num

private theorem harmonic227 : harmonic 227 = (7210530454341478178114292924106791866448071719960766673184657267908514585008387695857601640547547/1200881092808579751109445892858157237623011602251376919557525378451885327053551694768211209584000) := by
  rw [show harmonic 227 = _ from harmonic_succ 226, harmonic226]
  norm_num

private theorem harmonic228 : harmonic 228 = (7215797476678357913864772949952660977139400718216255168445874484480671976793710291010093794975547/1200881092808579751109445892858157237623011602251376919557525378451885327053551694768211209584000) := by
  rw [show harmonic 228 = _ from harmonic_succ 227, harmonic227]
  norm_num

private theorem harmonic229 : harmonic 229 = (1653618503252152542026142451432017521002545776073773810493662782324525768012813208336079690258984263/275001770253164763004063109464518007415669656915565314578673311665481739895263338101920366994736000) := by
  rw [show harmonic 229 = _ from harmonic_succ 228, harmonic228]
  norm_num

private theorem harmonic230 : harmonic 230 = (1654814163122818475778334030168819773208700861538624094470091796723071340794966527197392387506787463/275001770253164763004063109464518007415669656915565314578673311665481739895263338101920366994736000) := by
  rw [show harmonic 230 = _ from harmonic_succ 229, harmonic229]
  norm_num

private theorem harmonic231 : harmonic 231 = (1656004646976728279947182788218449721292751379533929572022380425777900266075898403119911523294643463/275001770253164763004063109464518007415669656915565314578673311665481739895263338101920366994736000) := by
  rw [show harmonic 231 = _ from harmonic_succ 230, harmonic230]
  norm_num

private theorem harmonic232 : harmonic 232 = (1657189999434716059098062370586831264428163748744772525964529879707492859782343503715178421428241463/275001770253164763004063109464518007415669656915565314578673311665481739895263338101920366994736000) := by
  rw [show harmonic 232 = _ from harmonic_succ 231, harmonic231]
  norm_num

private theorem harmonic233 : harmonic 233 = (386400271638542006532852595456196202619177823114447563864314135283511318069181299703738492559774996879/64075412468987389779946704505232695727851030061326718296830881618057245395596357777747445509773488000) := by
  rw [show harmonic 233 = _ from harmonic_succ 232, harmonic232]
  norm_num

private theorem harmonic234 : harmonic 234 = (386674098187554773155843820689124547472715648029239558386950164692135494331555643113045105574774028879/64075412468987389779946704505232695727851030061326718296830881618057245395596357777747445509773488000) := by
  rw [show harmonic 234 = _ from harmonic_succ 233, harmonic233]
  norm_num

private theorem harmonic235 : harmonic 235 = (386946759517210038644269125814678729156663950284819672081830296103276163460898606337631264917368809679/64075412468987389779946704505232695727851030061326718296830881618057245395596357777747445509773488000) := by
  rw [show harmonic 235 = _ from harmonic_succ 234, harmonic234]
  norm_num

private theorem harmonic236 : harmonic 236 = (387218265502248120804353645749022935494493827530842242922071104923691660263422319718045449008511917679/64075412468987389779946704505232695727851030061326718296830881618057245395596357777747445509773488000) := by
  rw [show harmonic 236 = _ from harmonic_succ 235, harmonic235]
  norm_num

private theorem harmonic237 : harmonic 237 = (387488625892412624558699412434699022818240034408738136248218070668915530497159013210778560592941341679/64075412468987389779946704505232695727851030061326718296830881618057245395596357777747445509773488000) := by
  rw [show harmonic 237 = _ from harmonic_succ 236, harmonic236]
  norm_num

private theorem harmonic238 : harmonic 238 = (387757850314551227036766415394805042548188988316558836745263578574873754217308577739256491036259717679/64075412468987389779946704505232695727851030061326718296830881618057245395596357777747445509773488000) := by
  rw [show harmonic 238 = _ from harmonic_succ 237, harmonic237]
  norm_num

private theorem harmonic239 : harmonic 239 = (92738201637646730651567119983863637864745019237718888700414826161012884503332346437460048803175846013281/15314023580087986157407262376750614278956396184657085672942580706715681649547529508881639476835863632000) := by
  rw [show harmonic 239 = _ from harmonic_succ 238, harmonic238]
  norm_num

private theorem harmonic240 : harmonic 240 = (92802010069230430593889650243766765424240670888488293224052086913957533176872127810413722300995995445081/15314023580087986157407262376750614278956396184657085672942580706715681649547529508881639476835863632000) := by
  rw [show harmonic 240 = _ from harmonic_succ 239, harmonic239]
  norm_num

private theorem harmonic241 : harmonic 241 = (22380598450264621759284812971124541081520958080310335752669495526970481177275730331818588714016870765896521/3690679682801204663935150232796898041228491480502357647179161950318479277540954611640475113917443135312000) := by
  rw [show harmonic 241 = _ from harmonic_succ 240, harmonic240]
  norm_num

private theorem harmonic242 : harmonic 242 = (22395849192755535828144049129111305123013637797171915742947095369740392248670527664924541090520661853232521/3690679682801204663935150232796898041228491480502357647179161950318479277540954611640475113917443135312000) := by
  rw [show harmonic 242 = _ from harmonic_succ 241, harmonic241]
  norm_num

private theorem harmonic243 : harmonic 243 = (201699334574903570774182929207660890479020091710862143821604568029527177618684413969937183707794010128548689/33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000) := by
  rw [show harmonic 243 = _ from harmonic_succ 242, harmonic242]
  norm_num

private theorem harmonic244 : harmonic 244 = (201835466202547877503590373273624710488737536068749525865967733839170072346134695082661627461995883031080689/33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000) := by
  rw [show harmonic 244 = _ from harmonic_succ 243, harmonic243]
  norm_num

private theorem harmonic245 : harmonic 245 = (201971042190895676858592072669931535314741848000686347167292682645508302197146403619415767364139789105439089/33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000) := by
  rw [show harmonic 245 = _ from harmonic_succ 244, harmonic244]
  norm_num

private theorem harmonic246 : harmonic 246 = (202106067057339623370687261093082641340640451347533994398287042229056539243885706836914809136600183366487089/33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000) := by
  rw [show harmonic 246 = _ from harmonic_succ 245, harmonic245]
  norm_num

private theorem harmonic247 : harmonic 247 = (202240545264405254309858987214925443293559708122127197713366444891213892739828494656772154383666001132551089/33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000) := by
  rw [show harmonic 247 = _ from harmonic_succ 246, harmonic246]
  norm_num

private theorem harmonic248 : harmonic 248 = (202374481220635943188792117666922104916023645312951880047336656413604482713610222848323623238606553504397089/33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000) := by
  rw [show harmonic 248 = _ from harmonic_succ 247, harmonic247]
  norm_num

private theorem harmonic249 : harmonic 249 = (202507879281460083116404231530758137375345157053211001408078071905784668711593630846334724748748147834589089/33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000) := by
  rw [show harmonic 249 = _ from harmonic_succ 248, harmonic248]
  norm_num

private theorem harmonic250 : harmonic 250 = (202640743750040926484305896939138825704829382746509086283376521735996133965585105212353781852849175787460321/33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000) := by
  rw [show harmonic 250 = _ from harmonic_succ 249, harmonic249]
  norm_num

private theorem harmonic251 : harmonic 251 = (50896042798405483389536196483819017334283231492698301875952119413287895938859729999805563521090400110870348571/8337245403447921335829504375888192675135162254454825924977726845769444687965016467695833282339504042669808000) := by
  rw [show harmonic 251 = _ from harmonic_succ 250, harmonic250]
  norm_num

private theorem harmonic252 : harmonic 252 = (50929127105562022759916472294834446670295672612755662296289332615056822306669114985788483494433017190404752571/8337245403447921335829504375888192675135162254454825924977726845769444687965016467695833282339504042669808000) := by
  rw [show harmonic 252 = _ from harmonic_succ 251, harmonic251]
  norm_num

private theorem harmonic253 : harmonic 253 = (50962080644706085690097616580905150989169724637476827616150904657925476238242099240601510503454121949466688571/8337245403447921335829504375888192675135162254454825924977726845769444687965016467695833282339504042669808000) := by
  rw [show harmonic 253 = _ from harmonic_succ 252, harmonic252]
  norm_num

private theorem harmonic254 : harmonic 254 = (50994904445507061758348913842227545448520650473124287560737431141570237831501804029844407484880655429949640571/8337245403447921335829504375888192675135162254454825924977726845769444687965016467695833282339504042669808000) := by
  rw [show harmonic 254 = _ from harmonic_succ 253, harmonic253]
  norm_num

private theorem harmonic255 : harmonic 255 = (51027599525520583018489421702525146204109415815298620211423618305671294477336960957168704870301594661489522171/8337245403447921335829504375888192675135162254454825924977726845769444687965016467695833282339504042669808000) := by
  rw [show harmonic 255 = _ from harmonic_succ 254, harmonic254]
  norm_num

private theorem harmonic256 : harmonic 256 = (102120333780755602922415011407986918913493325085710168750386125102325162741298648605491283438121466698312402217/16674490806895842671659008751776385350270324508909651849955453691538889375930032935391666564679008085339616000) := by
  rw [show harmonic 256 = _ from harmonic_succ 255, harmonic255]
  norm_num

private theorem logTwo :
    (69314718055994530 / 100000000000000000 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (69314718055994532 / 100000000000000000 : ℝ) := by
  have hl := Real.sum_range_le_log_div (x := (1/3:ℝ)) (by norm_num) (by norm_num) 19
  have hu := Real.log_div_le_sum_range_add (x := (1/3:ℝ)) (by norm_num) (by norm_num) 19
  norm_num [Finset.sum_range_succ] at hl hu
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

private theorem log256 : Real.log 256 = 8 * Real.log 2 := by
  rw [show (256:ℝ) = (2:ℝ)^8 by norm_num, Real.log_pow]
  norm_num

private theorem preciseEnclosure :
    (577215664896/1000000000000:ℝ) ≤ Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant ≤ (577215664904/1000000000000:ℝ) := by
  obtain ⟨hl,hu⟩ := enclosure 255
  change (harmonic 256 : ℝ) - Real.log 256 + correction 256 - fourth 256 ≤ _ at hl
  change _ ≤ (harmonic 256 : ℝ) - Real.log 256 + correction 256 at hu
  rw [harmonic256, log256] at hl hu
  norm_num [fourth, correction] at hl hu
  exact ⟨by linarith only [hl, logTwo.2], by linarith only [hu, logTwo.1]⟩

theorem target_bound : target_pred (577215664896/1000000000000) := preciseEnclosure.1

end SharpBounds

#print axioms SharpBounds.target_bound
