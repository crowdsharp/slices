import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b39-carmichael-totient-singleton-free-m500/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Verified Carmichael Totient Horizon: Every Value 1 ≤ m ≤ C Has Multiplicity #{φ(n) = m} ≠ 1 (`forall 1 <= m <= C, |{1 <= n <= 3000 : phi(n) = m}| != 1  (verified to 500)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ C + 0 * (m : ℝ) ∧ m ≤ 500 → (((Finset.Icc 1 3000).filter (fun n => Nat.totient n = m)).card) ≠ 1

private def scanDivisor (n p : ℕ) : ℕ → ℕ
| 0 => n
| fuel+1 => if n%p = 0 then p else scanDivisor n (p+1) fuel

private theorem scanDivisor_spec (n p fuel : ℕ) (hp : 2 ≤ p) (hle : p ≤ n.minFac) :
    scanDivisor n p fuel = if n.minFac < p+fuel then n.minFac else n := by
  induction fuel generalizing p with
  | zero => simp only [scanDivisor,Nat.add_zero,ite_eq_right (not_lt.mpr hle)]
  | succ k ih =>
    by_cases h : p = n.minFac
    · subst p
      rw [scanDivisor, ite_eq_left (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))]
      exact (ite_eq_left (by omega)).symm
    · have hd : ¬ p ∣ n := fun hD => h (hle.antisymm (Nat.minFac_le_of_dvd hp hD))
      have hr : n%p ≠ 0 := fun hR => hd (Nat.dvd_of_mod_eq_zero hR)
      rw [scanDivisor, ite_eq_right hr, ih (p+1) (by omega) (by omega)]
      have hEq : p+1+k = p+(k+1) := by omega
      rw [hEq]

private theorem scanDivisor_minFac (n : ℕ) (hn : 2 ≤ n) :
    scanDivisor n 2 (n.sqrt-1) = n.minFac := by
  have hprime := Nat.minFac_prime (show n ≠ 1 by omega)
  rw [scanDivisor_spec n 2 (n.sqrt-1) le_rfl hprime.two_le]
  split_ifs with he
  · rfl
  · by_contra h
    have hp : ¬ n.Prime := fun hP => h hP.minFac_eq.symm
    have hb := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (show 0 < n by omega) hp)
    omega

private def totientFuel : ℕ → ℕ → ℕ
| 0, _ => 0
| fuel+1, n =>
  if n < 2 then n
  else
    let p := scanDivisor n 2 (n.sqrt-1)
    let m := n/p
    (if m % p = 0 then p else p-1) * totientFuel fuel m

private theorem totientFuel_spec (fuel n : ℕ) (hn : n ≤ fuel) :
    totientFuel fuel n = n.totient := by
  induction fuel generalizing n with
  | zero =>
    have hz : n=0 := by omega
    subst n
    exact Nat.totient_zero.symm
  | succ fuel ih =>
    by_cases h : n < 2
    · have hd : n=0 ∨ n=1 := by omega
      rcases hd with rfl | rfl
      · exact Nat.totient_zero.symm
      · exact Nat.totient_one.symm
    · have hf := scanDivisor_minFac n (by omega)
      have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hm : n/n.minFac < n := Nat.div_lt_self (by omega) hp.one_lt
      have he : n.minFac*(n/n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      rw [totientFuel, ite_eq_right h, hf]
      dsimp only
      rw [ih (n/n.minFac) (by omega)]
      by_cases hd : n.minFac ∣ n/n.minFac
      · rw [ite_eq_left (Nat.mod_eq_zero_of_dvd hd), ← Nat.totient_mul_of_dvd hd,he]
      · have hh : n/n.minFac%n.minFac ≠ 0 := fun hz => hd (Nat.dvd_of_mod_eq_zero hz)
        rw [ite_eq_right hh, ← Nat.totient_mul_of_prime_of_not_dvd hp hd, he]

private def checkedTotient (n : ℕ) : ℕ := totientFuel n n

private theorem checkedTotient_spec (n : ℕ) :
    checkedTotient n = n.totient := totientFuel_spec n n le_rfl

private def totientPairs : Array (ℕ × ℕ) := #[
  (0,0), (1,2), (3,4), (0,0), (5,8), (0,0), (7,9), (0,0), (15,16), (0,0), (11,22), (0,0),
  (13,21), (0,0), (0,0), (0,0), (17,32), (0,0), (19,27), (0,0), (25,33), (0,0), (23,46), (0,0),
  (35,39), (0,0), (0,0), (0,0), (29,58), (0,0), (31,62), (0,0), (51,64), (0,0), (0,0), (0,0),
  (37,57), (0,0), (0,0), (0,0), (41,55), (0,0), (43,49), (0,0), (69,92), (0,0), (47,94), (0,0),
  (65,104), (0,0), (0,0), (0,0), (53,106), (0,0), (81,162), (0,0), (87,116), (0,0), (59,118), (0,0),
  (61,77), (0,0), (0,0), (0,0), (85,128), (0,0), (67,134), (0,0), (0,0), (0,0), (71,142), (0,0),
  (73,91), (0,0), (0,0), (0,0), (0,0), (0,0), (79,158), (0,0), (123,164), (0,0), (83,166), (0,0),
  (129,147), (0,0), (0,0), (0,0), (89,115), (0,0), (0,0), (0,0), (141,188), (0,0), (0,0), (0,0),
  (97,119), (0,0), (0,0), (0,0), (101,125), (0,0), (103,206), (0,0), (159,212), (0,0), (107,214), (0,0),
  (109,133), (0,0), (121,242), (0,0), (113,145), (0,0), (0,0), (0,0), (177,236), (0,0), (0,0), (0,0),
  (143,155), (0,0), (0,0), (0,0), (0,0), (0,0), (127,254), (0,0), (255,256), (0,0), (131,262), (0,0),
  (161,201), (0,0), (0,0), (0,0), (137,274), (0,0), (139,278), (0,0), (213,284), (0,0), (0,0), (0,0),
  (185,219), (0,0), (0,0), (0,0), (149,298), (0,0), (151,302), (0,0), (0,0), (0,0), (0,0), (0,0),
  (157,169), (0,0), (0,0), (0,0), (187,205), (0,0), (163,243), (0,0), (249,332), (0,0), (167,334), (0,0),
  (203,215), (0,0), (0,0), (0,0), (173,346), (0,0), (0,0), (0,0), (267,345), (0,0), (179,358), (0,0),
  (181,209), (0,0), (0,0), (0,0), (235,376), (0,0), (0,0), (0,0), (0,0), (0,0), (191,382), (0,0),
  (193,221), (0,0), (0,0), (0,0), (197,394), (0,0), (199,398), (0,0), (275,303), (0,0), (0,0), (0,0),
  (309,412), (0,0), (0,0), (0,0), (265,424), (0,0), (211,422), (0,0), (321,428), (0,0), (0,0), (0,0),
  (247,259), (0,0), (0,0), (0,0), (253,363), (0,0), (223,446), (0,0), (339,435), (0,0), (227,454), (0,0),
  (229,458), (0,0), (0,0), (0,0), (233,295), (0,0), (0,0), (0,0), (0,0), (0,0), (239,478), (0,0),
  (241,287), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (251,502), (0,0),
  (301,381), (0,0), (0,0), (0,0), (257,512), (0,0), (0,0), (0,0), (393,524), (0,0), (263,526), (0,0),
  (299,335), (0,0), (0,0), (0,0), (269,538), (0,0), (271,542), (0,0), (289,411), (0,0), (0,0), (0,0),
  (277,329), (0,0), (0,0), (0,0), (281,319), (0,0), (283,566), (0,0), (0,0), (0,0), (0,0), (0,0),
  (323,365), (0,0), (0,0), (0,0), (293,586), (0,0), (343,686), (0,0), (447,596), (0,0), (0,0), (0,0),
  (341,453), (0,0), (0,0), (0,0), (0,0), (0,0), (307,614), (0,0), (0,0), (0,0), (311,622), (0,0),
  (313,371), (0,0), (0,0), (0,0), (317,634), (0,0), (0,0), (0,0), (425,561), (0,0), (0,0), (0,0),
  (489,513), (0,0), (0,0), (0,0), (415,664), (0,0), (331,662), (0,0), (501,668), (0,0), (0,0), (0,0),
  (337,377), (0,0), (0,0), (0,0), (0,0), (0,0), (361,722), (0,0), (519,692), (0,0), (347,694), (0,0),
  (349,413), (0,0), (0,0), (0,0), (353,391), (0,0), (0,0), (0,0), (537,716), (0,0), (359,718), (0,0),
  (403,407), (0,0), (0,0), (0,0), (0,0), (0,0), (367,734), (0,0), (705,752), (0,0), (0,0), (0,0),
  (373,746), (0,0), (0,0), (0,0), (0,0), (0,0), (379,758), (0,0), (573,764), (0,0), (383,766), (0,0),
  (485,579), (0,0), (0,0), (0,0), (389,778), (0,0), (0,0), (0,0), (591,788), (0,0), (0,0), (0,0),
  (397,437), (0,0), (0,0), (0,0), (401,451), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (409,515), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (795,848), (0,0), (419,838), (0,0),
  (421,473), (0,0), (0,0), (0,0), (535,856), (0,0), (0,0), (0,0), (0,0), (0,0), (431,862), (0,0),
  (433,481), (0,0), (0,0), (0,0), (0,0), (0,0), (439,878), (0,0), (575,605), (0,0), (443,886), (0,0),
  (669,892), (0,0), (0,0), (0,0), (449,493), (0,0), (0,0), (0,0), (681,908), (0,0), (0,0), (0,0),
  (457,687), (0,0), (0,0), (0,0), (461,517), (0,0), (463,926), (0,0), (699,885), (0,0), (467,934), (0,0),
  (553,711), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (717,956), (0,0), (479,958), (0,0),
  (527,533), (0,0), (0,0), (0,0), (0,0), (0,0), (487,729), (0,0), (0,0), (0,0), (491,982), (0,0),
  (581,747), (0,0), (0,0), (0,0), (0,0), (0,0), (499,998), (0,0), (625,753)
]

private def totientPair (m : ℕ) : ℕ × ℕ := (totientPairs[m]?).getD (0,0)

private def totientPairOK (n : ℕ) : Bool :=
  let m := checkedTotient n
  if m ≤ 500 then
    let a := (totientPair m).1
    let b := (totientPair m).2
    decide (1 ≤ a ∧ a ≤ 3000 ∧ 1 ≤ b ∧ b ≤ 3000 ∧ a ≠ b ∧
      checkedTotient a = m ∧ checkedTotient b = m)
  else true

private def totientPairBlock (start : ℕ) : ℕ → Bool
| 0 => true
| k+1 => totientPairBlock start k && totientPairOK (start+k+1)

private theorem totientPairBlock_correct (start k : ℕ)
    (hc : totientPairBlock start k = true) (n : ℕ) (hlo : start < n) (hhi : n ≤ start+k) :
    totientPairOK n = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [totientPairBlock,Bool.and_eq_true] at hc
    by_cases he : n = start+k+1
    · subst n
      exact hc.2
    · exact ih hc.1 (by omega)

set_option maxRecDepth 8192

private theorem totientPairCert0 : totientPairBlock 0 100 = true := by decide +kernel
private theorem totientPairCert1 : totientPairBlock 100 100 = true := by decide +kernel
private theorem totientPairCert2 : totientPairBlock 200 100 = true := by decide +kernel
private theorem totientPairCert3 : totientPairBlock 300 100 = true := by decide +kernel
private theorem totientPairCert4 : totientPairBlock 400 100 = true := by decide +kernel
private theorem totientPairCert5 : totientPairBlock 500 100 = true := by decide +kernel
private theorem totientPairCert6 : totientPairBlock 600 100 = true := by decide +kernel
private theorem totientPairCert7 : totientPairBlock 700 100 = true := by decide +kernel
private theorem totientPairCert8 : totientPairBlock 800 100 = true := by decide +kernel
private theorem totientPairCert9 : totientPairBlock 900 100 = true := by decide +kernel
private theorem totientPairCert10 : totientPairBlock 1000 100 = true := by decide +kernel
private theorem totientPairCert11 : totientPairBlock 1100 100 = true := by decide +kernel
private theorem totientPairCert12 : totientPairBlock 1200 100 = true := by decide +kernel
private theorem totientPairCert13 : totientPairBlock 1300 100 = true := by decide +kernel
private theorem totientPairCert14 : totientPairBlock 1400 100 = true := by decide +kernel
private theorem totientPairCert15 : totientPairBlock 1500 100 = true := by decide +kernel
private theorem totientPairCert16 : totientPairBlock 1600 100 = true := by decide +kernel
private theorem totientPairCert17 : totientPairBlock 1700 100 = true := by decide +kernel
private theorem totientPairCert18 : totientPairBlock 1800 100 = true := by decide +kernel
private theorem totientPairCert19 : totientPairBlock 1900 100 = true := by decide +kernel
private theorem totientPairCert20 : totientPairBlock 2000 100 = true := by decide +kernel
private theorem totientPairCert21 : totientPairBlock 2100 100 = true := by decide +kernel
private theorem totientPairCert22 : totientPairBlock 2200 100 = true := by decide +kernel
private theorem totientPairCert23 : totientPairBlock 2300 100 = true := by decide +kernel
private theorem totientPairCert24 : totientPairBlock 2400 100 = true := by decide +kernel
private theorem totientPairCert25 : totientPairBlock 2500 100 = true := by decide +kernel
private theorem totientPairCert26 : totientPairBlock 2600 100 = true := by decide +kernel
private theorem totientPairCert27 : totientPairBlock 2700 100 = true := by decide +kernel
private theorem totientPairCert28 : totientPairBlock 2800 100 = true := by decide +kernel
private theorem totientPairCert29 : totientPairBlock 2900 100 = true := by decide +kernel

theorem target_bound : target_pred (500) := by
  intro m hm h
  obtain ⟨n,hn⟩ := Finset.card_eq_one.mp h
  have hmem : n ∈ (Finset.Icc 1 3000).filter (fun i => i.totient = m) := by
    simpa only [hn] using Finset.mem_singleton_self n
  obtain ⟨hRange,hPhi⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hRange
  let q := (n-1)/100
  have hq : q < 30 := by dsimp [q]; omega
  have hAll (b : ℕ) (hb : b < 30) : totientPairBlock (100*b) 100 = true := by
    interval_cases b
    case «0» => exact totientPairCert0
    case «1» => exact totientPairCert1
    case «2» => exact totientPairCert2
    case «3» => exact totientPairCert3
    case «4» => exact totientPairCert4
    case «5» => exact totientPairCert5
    case «6» => exact totientPairCert6
    case «7» => exact totientPairCert7
    case «8» => exact totientPairCert8
    case «9» => exact totientPairCert9
    case «10» => exact totientPairCert10
    case «11» => exact totientPairCert11
    case «12» => exact totientPairCert12
    case «13» => exact totientPairCert13
    case «14» => exact totientPairCert14
    case «15» => exact totientPairCert15
    case «16» => exact totientPairCert16
    case «17» => exact totientPairCert17
    case «18» => exact totientPairCert18
    case «19» => exact totientPairCert19
    case «20» => exact totientPairCert20
    case «21» => exact totientPairCert21
    case «22» => exact totientPairCert22
    case «23» => exact totientPairCert23
    case «24» => exact totientPairCert24
    case «25» => exact totientPairCert25
    case «26» => exact totientPairCert26
    case «27» => exact totientPairCert27
    case «28» => exact totientPairCert28
    case «29» => exact totientPairCert29
  have hOK := totientPairBlock_correct (100*q) 100 (hAll q hq) n (by dsimp [q]; omega) (by dsimp [q]; omega)
  have hPhi' : checkedTotient n = m := (checkedTotient_spec n).trans hPhi
  unfold totientPairOK at hOK
  rw [hPhi',ite_eq_left hm.2.2] at hOK
  obtain ⟨ha₀,ha₁,hb₀,hb₁,hab,hea,heb⟩ := of_decide_eq_true hOK
  have member {p : ℕ} (lo : 1 ≤ p) (hi : p ≤ 3000) (phi : checkedTotient p = m) :
      p ∈ (Finset.Icc 1 3000).filter (fun i => i.totient = m) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi⟩, (checkedTotient_spec _).symm.trans phi⟩
  have ha := member ha₀ ha₁ hea
  have hb := member hb₀ hb₁ heb
  rw [hn,Finset.mem_singleton] at ha hb
  exact hab (ha.trans hb.symm)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
