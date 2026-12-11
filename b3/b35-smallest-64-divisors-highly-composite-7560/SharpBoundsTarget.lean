import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sm/b35-smallest-64-divisors-highly-composite-7560/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Smallest Positive Integer n With d(n) ≥ 64 Divisors (Ramanujan Highly Composite n = 7,560) (`min {n >= 1 : d(n) >= 64} = C = 7560`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → (n : ℝ) < C → n.divisors.card < 64) ∧ ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ C ∧ 64 ≤ n.divisors.card

private def minTrial (n k : ℕ) : ℕ → ℕ
  | 0 => n
  | f+1 => if n<k*k then n else if k∣n then k else minTrial n (k+2) f

private theorem minTrial_eq (n k f : ℕ) (h : n<(k+2*f)*(k+2*f)) :
    minTrial n k f = Nat.minFacAux n k := by
  induction f generalizing k with
  | zero =>
    simp only [mul_zero,add_zero] at h
    rw [minTrial,Nat.minFacAux,ite_eq_left h]
  | succ f ih =>
    rw [minTrial,Nat.minFacAux ]
    split
    · rfl
    · split
      · rfl
      · apply ih
        have he : k+2*(f+1)=k+2+2*f := by omega
        rwa [he] at h

private def minSmall (n : ℕ) : ℕ :=
  if 2∣n then 2 else minTrial n 3 44

private theorem minSmall_eq (n : ℕ) (hn : n≤7560) : minSmall n=n.minFac := by
  rw [minSmall,Nat.minFac_eq ]
  split
  · rfl
  · apply minTrial_eq
    omega

private def removePower (p n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (n,0)
  | f+1 =>
    if n%p=0 then
      let a := removePower p (n/p) f
      (a.1,a.2+1)
    else (n,0)

private theorem removePower_spec (p n f : ℕ) (hp : 2≤p) (hn : 0<n) (hf : n≤2^f) :
    let a := removePower p n f
    p^a.2*a.1=n ∧ 0<a.1 ∧ ¬p ∣ a.1 := by
  induction f generalizing n with
  | zero =>
    have he : n=1 := by norm_num at hf; omega
    subst n
    simp only [removePower,pow_zero,one_mul,true_and,Nat.dvd_one]
    omega
  | succ f ih =>
    rw [removePower]
    split
    · rename_i hmod
      have hd : p ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hmod
      have hq₀ : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
      have hqe : n/p*p=n := Nat.div_mul_cancel hd
      have hqf : n/p≤2^f := by
        have ht := Nat.mul_le_mul_left (n/p) hp
        rw [hqe] at ht
        rw [pow_succ] at hf
        omega
      obtain ⟨he,hpos,hnot⟩ := ih _ hq₀ hqf
      dsimp only
      refine ⟨?_,hpos,hnot⟩
      rw [pow_succ,mul_assoc,mul_comm p,← mul_assoc,he,hqe]
    · rename_i hnmod
      exact ⟨by simp only [pow_zero,one_mul],hn,fun h => hnmod (Nat.dvd_iff_mod_eq_zero.mp h)⟩

private def fastTau (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | f+1 =>
    if n≤1 then 1 else
      let a := removePower (minSmall n) n 13
      (a.2+1)*fastTau a.1 f

private theorem card_prime_power (p e : ℕ) (hp : Nat.Prime p) :
    (p^e).divisors.card=e+1 := by
  rw [Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range]

private theorem fastTau_spec (n f : ℕ) (hn : 0<n) (hN : n≤7560) (hf : n≤2^f) :
    fastTau n f=n.divisors.card := by
  induction f generalizing n with
  | zero =>
    have he : n=1 := by norm_num at hf; omega
    subst n
    decide
  | succ f ih =>
    rw [fastTau]
    split
    · have he : n=1 := by omega
      subst n
      decide
    · rename_i h1
      let p := minSmall n
      have hpe : p=n.minFac := minSmall_eq n hN
      have hp : Nat.Prime p := by rw [hpe]; exact Nat.minFac_prime (by omega)
      have hpd : p ∣ n := by rw [hpe]; exact Nat.minFac_dvd n
      let a := removePower p n 13
      obtain ⟨he,ha,hcop⟩ := removePower_spec p n 13 hp.two_le hn (by omega)
      change p^a.2*a.1=n at he
      change 0<a.1 at ha
      change ¬p ∣ a.1 at hcop
      have hae : a.2≠0 := by
        intro hz
        rw [hz,pow_zero,one_mul] at he
        exact hcop (by rwa [he])
      have hp2 : 2 ≤ p^a.2 := by
        exact hp.two_le.trans (Nat.le_pow (by omega))
      have hqa : 2*a.1 ≤ n := (Nat.mul_le_mul_right _ hp2).trans_eq he
      have hqf : a.1≤2^f := by rw [pow_succ] at hf; omega
      have hcop' : (p^a.2).Coprime a.1 := (hp.coprime_iff_not_dvd.mpr hcop).pow_left _
      change (a.2+1)*fastTau a.1 f = n.divisors.card
      rw [ih a.1 ha (by omega) hqf,← card_prime_power p a.2 hp,← hcop'.card_divisors_mul,he]

private def divisorsFast (n : ℕ) : ℕ := fastTau n 13

private theorem divisorsFast_spec (n : ℕ) (hn : 0<n) (hN : n≤7560) :
    divisorsFast n=n.divisors.card := fastTau_spec n 13 hn hN (by omega)
private def scan (p : ℕ → Bool) (start k : ℕ) : Bool :=
  Nat.rec true (fun i t => t && p (start+i)) k

private theorem scan_sound (p : ℕ → Bool) (s k : ℕ) :
    scan p s k=true → ∀ i<k, p (s+i)=true := by
  induction k with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro h i hi
    change (scan p s k && p (s+k))=true at h
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    by_cases h' : i<k
    · exact ih h1 i h'
    · have he : i=k := by omega
      rwa [he]
private def histCap (n : ℕ) : ℕ := if n<2 then 1 else if n<4 then 2 else if n<6 then 3 else if n<12 then 4 else if n<24 then 6 else if n<36 then 8 else if n<48 then 9 else if n<60 then 10 else if n<120 then 12 else if n<180 then 16 else if n<240 then 18 else if n<360 then 20 else if n<720 then 24 else if n<840 then 30 else if n<1260 then 32 else if n<1680 then 36 else if n<2520 then 40 else if n<5040 then 48 else 60
private def capGood (n : ℕ) : Bool := decide (7559<n) || Nat.ble (divisorsFast n) (histCap n)
set_option maxRecDepth 8192 in
private theorem cap_chunk_0 : scan capGood (0*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_1 : scan capGood (1*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_2 : scan capGood (2*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_3 : scan capGood (3*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_4 : scan capGood (4*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_5 : scan capGood (5*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_6 : scan capGood (6*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_7 : scan capGood (7*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_8 : scan capGood (8*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_9 : scan capGood (9*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_10 : scan capGood (10*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_11 : scan capGood (11*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_12 : scan capGood (12*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_13 : scan capGood (13*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_14 : scan capGood (14*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_15 : scan capGood (15*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_16 : scan capGood (16*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_17 : scan capGood (17*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_18 : scan capGood (18*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_19 : scan capGood (19*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_20 : scan capGood (20*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_21 : scan capGood (21*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_22 : scan capGood (22*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_23 : scan capGood (23*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_24 : scan capGood (24*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_25 : scan capGood (25*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_26 : scan capGood (26*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_27 : scan capGood (27*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_28 : scan capGood (28*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_29 : scan capGood (29*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_30 : scan capGood (30*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_31 : scan capGood (31*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_32 : scan capGood (32*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_33 : scan capGood (33*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_34 : scan capGood (34*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_35 : scan capGood (35*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_36 : scan capGood (36*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_37 : scan capGood (37*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_38 : scan capGood (38*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_39 : scan capGood (39*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_40 : scan capGood (40*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_41 : scan capGood (41*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_42 : scan capGood (42*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_43 : scan capGood (43*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_44 : scan capGood (44*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_45 : scan capGood (45*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_46 : scan capGood (46*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_47 : scan capGood (47*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_48 : scan capGood (48*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_49 : scan capGood (49*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_50 : scan capGood (50*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_51 : scan capGood (51*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_52 : scan capGood (52*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_53 : scan capGood (53*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_54 : scan capGood (54*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_55 : scan capGood (55*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_56 : scan capGood (56*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_57 : scan capGood (57*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_58 : scan capGood (58*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_59 : scan capGood (59*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_60 : scan capGood (60*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_61 : scan capGood (61*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_62 : scan capGood (62*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_63 : scan capGood (63*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_64 : scan capGood (64*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_65 : scan capGood (65*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_66 : scan capGood (66*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_67 : scan capGood (67*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_68 : scan capGood (68*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_69 : scan capGood (69*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_70 : scan capGood (70*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_71 : scan capGood (71*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_72 : scan capGood (72*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_73 : scan capGood (73*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_74 : scan capGood (74*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_75 : scan capGood (75*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_76 : scan capGood (76*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_77 : scan capGood (77*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_78 : scan capGood (78*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_79 : scan capGood (79*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_80 : scan capGood (80*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_81 : scan capGood (81*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_82 : scan capGood (82*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_83 : scan capGood (83*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_84 : scan capGood (84*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_85 : scan capGood (85*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_86 : scan capGood (86*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_87 : scan capGood (87*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_88 : scan capGood (88*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_89 : scan capGood (89*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_90 : scan capGood (90*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_91 : scan capGood (91*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_92 : scan capGood (92*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_93 : scan capGood (93*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_94 : scan capGood (94*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_95 : scan capGood (95*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_96 : scan capGood (96*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_97 : scan capGood (97*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_98 : scan capGood (98*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_99 : scan capGood (99*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_100 : scan capGood (100*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_101 : scan capGood (101*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_102 : scan capGood (102*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_103 : scan capGood (103*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_104 : scan capGood (104*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_105 : scan capGood (105*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_106 : scan capGood (106*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_107 : scan capGood (107*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_108 : scan capGood (108*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_109 : scan capGood (109*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_110 : scan capGood (110*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_111 : scan capGood (111*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_112 : scan capGood (112*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_113 : scan capGood (113*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_114 : scan capGood (114*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_115 : scan capGood (115*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_116 : scan capGood (116*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_117 : scan capGood (117*64) 64=true := rfl
set_option maxRecDepth 8192 in
private theorem cap_chunk_118 : scan capGood (118*64) 64=true := rfl
private theorem cap_chunks (i : Fin 119) : scan capGood (i.val*64) 64=true := by
  fin_cases i
  · exact cap_chunk_0
  · exact cap_chunk_1
  · exact cap_chunk_2
  · exact cap_chunk_3
  · exact cap_chunk_4
  · exact cap_chunk_5
  · exact cap_chunk_6
  · exact cap_chunk_7
  · exact cap_chunk_8
  · exact cap_chunk_9
  · exact cap_chunk_10
  · exact cap_chunk_11
  · exact cap_chunk_12
  · exact cap_chunk_13
  · exact cap_chunk_14
  · exact cap_chunk_15
  · exact cap_chunk_16
  · exact cap_chunk_17
  · exact cap_chunk_18
  · exact cap_chunk_19
  · exact cap_chunk_20
  · exact cap_chunk_21
  · exact cap_chunk_22
  · exact cap_chunk_23
  · exact cap_chunk_24
  · exact cap_chunk_25
  · exact cap_chunk_26
  · exact cap_chunk_27
  · exact cap_chunk_28
  · exact cap_chunk_29
  · exact cap_chunk_30
  · exact cap_chunk_31
  · exact cap_chunk_32
  · exact cap_chunk_33
  · exact cap_chunk_34
  · exact cap_chunk_35
  · exact cap_chunk_36
  · exact cap_chunk_37
  · exact cap_chunk_38
  · exact cap_chunk_39
  · exact cap_chunk_40
  · exact cap_chunk_41
  · exact cap_chunk_42
  · exact cap_chunk_43
  · exact cap_chunk_44
  · exact cap_chunk_45
  · exact cap_chunk_46
  · exact cap_chunk_47
  · exact cap_chunk_48
  · exact cap_chunk_49
  · exact cap_chunk_50
  · exact cap_chunk_51
  · exact cap_chunk_52
  · exact cap_chunk_53
  · exact cap_chunk_54
  · exact cap_chunk_55
  · exact cap_chunk_56
  · exact cap_chunk_57
  · exact cap_chunk_58
  · exact cap_chunk_59
  · exact cap_chunk_60
  · exact cap_chunk_61
  · exact cap_chunk_62
  · exact cap_chunk_63
  · exact cap_chunk_64
  · exact cap_chunk_65
  · exact cap_chunk_66
  · exact cap_chunk_67
  · exact cap_chunk_68
  · exact cap_chunk_69
  · exact cap_chunk_70
  · exact cap_chunk_71
  · exact cap_chunk_72
  · exact cap_chunk_73
  · exact cap_chunk_74
  · exact cap_chunk_75
  · exact cap_chunk_76
  · exact cap_chunk_77
  · exact cap_chunk_78
  · exact cap_chunk_79
  · exact cap_chunk_80
  · exact cap_chunk_81
  · exact cap_chunk_82
  · exact cap_chunk_83
  · exact cap_chunk_84
  · exact cap_chunk_85
  · exact cap_chunk_86
  · exact cap_chunk_87
  · exact cap_chunk_88
  · exact cap_chunk_89
  · exact cap_chunk_90
  · exact cap_chunk_91
  · exact cap_chunk_92
  · exact cap_chunk_93
  · exact cap_chunk_94
  · exact cap_chunk_95
  · exact cap_chunk_96
  · exact cap_chunk_97
  · exact cap_chunk_98
  · exact cap_chunk_99
  · exact cap_chunk_100
  · exact cap_chunk_101
  · exact cap_chunk_102
  · exact cap_chunk_103
  · exact cap_chunk_104
  · exact cap_chunk_105
  · exact cap_chunk_106
  · exact cap_chunk_107
  · exact cap_chunk_108
  · exact cap_chunk_109
  · exact cap_chunk_110
  · exact cap_chunk_111
  · exact cap_chunk_112
  · exact cap_chunk_113
  · exact cap_chunk_114
  · exact cap_chunk_115
  · exact cap_chunk_116
  · exact cap_chunk_117
  · exact cap_chunk_118

private theorem hist_cap (n : ℕ) (hn : 0<n) (hN : n≤7559) :
    n.divisors.card ≤ histCap n := by
  let b : Fin 119 := ⟨n/64,by omega⟩
  have hb := scan_sound capGood (b.val*64) 64 (cap_chunks b) (n%64) (by omega)
  have he : b.val*64+n%64=n := by dsimp [b]; omega
  rw [he] at hb
  simp only [capGood,decide_eq_false (not_lt_of_ge hN),Bool.false_or,Nat.ble_eq,
    divisorsFast_spec n hn (by omega : n≤7560)] at hb
  exact hb

theorem target_bound : target_pred (7560) := by
  constructor
  · intro n hn hl
    have hn' : n<7560 := by exact_mod_cast hl
    have h := hist_cap n (by omega) (by omega)
    have h' : histCap n < 64 := by
      unfold histCap
      by_cases hCut2 : n<2
      · rw [ite_eq_left hCut2]
        omega
      rw [ite_eq_right hCut2]
      by_cases hCut4 : n<4
      · rw [ite_eq_left hCut4]
        omega
      rw [ite_eq_right hCut4]
      by_cases hCut6 : n<6
      · rw [ite_eq_left hCut6]
        omega
      rw [ite_eq_right hCut6]
      by_cases hCut12 : n<12
      · rw [ite_eq_left hCut12]
        omega
      rw [ite_eq_right hCut12]
      by_cases hCut24 : n<24
      · rw [ite_eq_left hCut24]
        omega
      rw [ite_eq_right hCut24]
      by_cases hCut36 : n<36
      · rw [ite_eq_left hCut36]
        omega
      rw [ite_eq_right hCut36]
      by_cases hCut48 : n<48
      · rw [ite_eq_left hCut48]
        omega
      rw [ite_eq_right hCut48]
      by_cases hCut60 : n<60
      · rw [ite_eq_left hCut60]
        omega
      rw [ite_eq_right hCut60]
      by_cases hCut120 : n<120
      · rw [ite_eq_left hCut120]
        omega
      rw [ite_eq_right hCut120]
      by_cases hCut180 : n<180
      · rw [ite_eq_left hCut180]
        omega
      rw [ite_eq_right hCut180]
      by_cases hCut240 : n<240
      · rw [ite_eq_left hCut240]
        omega
      rw [ite_eq_right hCut240]
      by_cases hCut360 : n<360
      · rw [ite_eq_left hCut360]
        omega
      rw [ite_eq_right hCut360]
      by_cases hCut720 : n<720
      · rw [ite_eq_left hCut720]
        omega
      rw [ite_eq_right hCut720]
      by_cases hCut840 : n<840
      · rw [ite_eq_left hCut840]
        omega
      rw [ite_eq_right hCut840]
      by_cases hCut1260 : n<1260
      · rw [ite_eq_left hCut1260]
        omega
      rw [ite_eq_right hCut1260]
      by_cases hCut1680 : n<1680
      · rw [ite_eq_left hCut1680]
        omega
      rw [ite_eq_right hCut1680]
      by_cases hCut2520 : n<2520
      · rw [ite_eq_left hCut2520]
        omega
      rw [ite_eq_right hCut2520]
      by_cases hCut5040 : n<5040
      · rw [ite_eq_left hCut5040]
        omega
      rw [ite_eq_right hCut5040]
      all_goals omega
    exact lt_of_le_of_lt h h'
  · refine ⟨7560,by decide,by norm_num,?_⟩
    have h := divisorsFast_spec 7560 (by decide) (by decide)
    rw [show divisorsFast 7560 = 64 by rfl] at h
    omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
