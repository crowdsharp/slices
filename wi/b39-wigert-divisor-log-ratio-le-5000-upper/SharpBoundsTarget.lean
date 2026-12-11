import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/wi/b39-wigert-divisor-log-ratio-le-5000-upper/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Finite Wigert–Ramanujan Divisor Exponent max_{3≤n≤5000} (log d(n)) · log(log n) / log n ≤ C (`max_{3 <= n <= 5000} log(d(n)) * log(log n) / log(n) <= C  (1.017335... at n = 2520; asymptotic log 2 = 0.6931...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n ∧ n ≤ 5000 → Real.log ((((Finset.Icc 1 n).filter (fun d => d ∣ n)).card : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) ≤ C * Real.log (n : ℝ)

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
private def histCap (n : ℕ) : ℕ := if n<2 then 1 else if n<4 then 2 else if n<6 then 3 else if n<12 then 4 else if n<24 then 6 else if n<36 then 8 else if n<48 then 9 else if n<60 then 10 else if n<120 then 12 else if n<180 then 16 else if n<240 then 18 else if n<360 then 20 else if n<720 then 24 else if n<840 then 30 else if n<1260 then 32 else if n<1680 then 36 else if n<2520 then 40 else 48
private def capGood (n : ℕ) : Bool := decide (5000<n) || Nat.ble (divisorsFast n) (histCap n)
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
private theorem cap_chunks (i : Fin 79) : scan capGood (i.val*64) 64=true := by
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

private theorem hist_cap (n : ℕ) (hn : 0<n) (hN : n≤5000) :
    n.divisors.card ≤ histCap n := by
  let b : Fin 79 := ⟨n/64,by omega⟩
  have hb := scan_sound capGood (b.val*64) 64 (cap_chunks b) (n%64) (by omega)
  have he : b.val*64+n%64=n := by dsimp [b]; omega
  rw [he] at hb
  simp only [capGood,decide_eq_false (not_lt_of_ge hN),Bool.false_or,Nat.ble_eq,
    divisorsFast_spec n hn (by omega : n≤7560)] at hb
  exact hb
private theorem log_bracket_of_series (q l u : ℝ) (hq : 1 ≤ q)
    (hlo : l ≤ 2*∑ j ∈ Finset.range 16, ((q-1)/(q+1))^(2*j+1)/(2*j+1))
    (hhi : 2*((∑ j ∈ Finset.range 16, ((q-1)/(q+1))^(2*j+1)/(2*j+1)) +
      ((q-1)/(q+1))^33/(1-((q-1)/(q+1))^2)) ≤ u) :
    l ≤ Real.log q ∧ Real.log q ≤ u := by
  let z := (q-1)/(q+1)
  have hden : 0 < q+1 := by linarith
  have h0 : 0 ≤ z := div_nonneg (by linarith) hden.le
  have h1 : z < 1 := (div_lt_iff₀ hden).2 (by linarith)
  have heq : (1+z)/(1-z) = q := by
    have hj : 1-z ≠ 0 := by linarith
    apply (div_eq_iff hj).2
    dsimp only [z]
    field_simp [hden.ne']
    ring
  have hl := Real.sum_range_le_log_div h0 h1 16
  have hu := Real.log_div_le_sum_range_add h0 h1 16
  rw [heq] at hl hu
  constructor <;> linarith only [hl, hu, hlo, hhi]

private theorem log_two_bounds : (0.693147180559945 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (0.693147180559946 : ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logD6_scaled : (405465108108/1000000000000:ℝ) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ (405465108109/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logD6 : (1791759469226/1000000000000:ℝ) ≤ Real.log (6/1) ∧
    Real.log (6/1) ≤ (1791759469231/1000000000000:ℝ) := by
  rw [show (6/1:ℝ) = 2^2*(3/2) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logD6_scaled.1,log_two_bounds.1]
  · linarith only [logD6_scaled.2,log_two_bounds.2]

private theorem logD8_scaled : (0/1000000000000:ℝ) ≤ Real.log (1/1) ∧
    Real.log (1/1) ≤ (0/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logD8 : (2079441541677/1000000000000:ℝ) ≤ Real.log (8/1) ∧
    Real.log (8/1) ≤ (2079441541682/1000000000000:ℝ) := by
  rw [show (8/1:ℝ) = 2^3*(1/1) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logD8_scaled.1,log_two_bounds.1]
  · linarith only [logD8_scaled.2,log_two_bounds.2]

private theorem logD9_scaled : (117783035656/1000000000000:ℝ) ≤ Real.log (9/8) ∧
    Real.log (9/8) ≤ (117783035657/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logD9 : (2197224577334/1000000000000:ℝ) ≤ Real.log (9/1) ∧
    Real.log (9/1) ≤ (2197224577339/1000000000000:ℝ) := by
  rw [show (9/1:ℝ) = 2^3*(9/8) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logD9_scaled.1,log_two_bounds.1]
  · linarith only [logD9_scaled.2,log_two_bounds.2]

private theorem logD10_scaled : (223143551314/1000000000000:ℝ) ≤ Real.log (5/4) ∧
    Real.log (5/4) ≤ (223143551315/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logD10 : (2302585092992/1000000000000:ℝ) ≤ Real.log (10/1) ∧
    Real.log (10/1) ≤ (2302585092997/1000000000000:ℝ) := by
  rw [show (10/1:ℝ) = 2^3*(5/4) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logD10_scaled.1,log_two_bounds.1]
  · linarith only [logD10_scaled.2,log_two_bounds.2]

private theorem logD12_scaled : (405465108108/1000000000000:ℝ) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ (405465108109/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logD12 : (2484906649786/1000000000000:ℝ) ≤ Real.log (12/1) ∧
    Real.log (12/1) ≤ (2484906649791/1000000000000:ℝ) := by
  rw [show (12/1:ℝ) = 2^3*(3/2) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logD12_scaled.1,log_two_bounds.1]
  · linarith only [logD12_scaled.2,log_two_bounds.2]

private theorem logD16_scaled : (0/1000000000000:ℝ) ≤ Real.log (1/1) ∧
    Real.log (1/1) ≤ (0/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logD16 : (2772588722237/1000000000000:ℝ) ≤ Real.log (16/1) ∧
    Real.log (16/1) ≤ (2772588722242/1000000000000:ℝ) := by
  rw [show (16/1:ℝ) = 2^4*(1/1) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logD16_scaled.1,log_two_bounds.1]
  · linarith only [logD16_scaled.2,log_two_bounds.2]

private theorem logD18_scaled : (117783035656/1000000000000:ℝ) ≤ Real.log (9/8) ∧
    Real.log (9/8) ≤ (117783035657/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logD18 : (2890371757894/1000000000000:ℝ) ≤ Real.log (18/1) ∧
    Real.log (18/1) ≤ (2890371757899/1000000000000:ℝ) := by
  rw [show (18/1:ℝ) = 2^4*(9/8) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logD18_scaled.1,log_two_bounds.1]
  · linarith only [logD18_scaled.2,log_two_bounds.2]

private theorem logD20_scaled : (223143551314/1000000000000:ℝ) ≤ Real.log (5/4) ∧
    Real.log (5/4) ≤ (223143551315/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logD20 : (2995732273551/1000000000000:ℝ) ≤ Real.log (20/1) ∧
    Real.log (20/1) ≤ (2995732273556/1000000000000:ℝ) := by
  rw [show (20/1:ℝ) = 2^4*(5/4) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logD20_scaled.1,log_two_bounds.1]
  · linarith only [logD20_scaled.2,log_two_bounds.2]

private theorem logD24_scaled : (405465108108/1000000000000:ℝ) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ (405465108109/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logD24 : (3178053830345/1000000000000:ℝ) ≤ Real.log (24/1) ∧
    Real.log (24/1) ≤ (3178053830350/1000000000000:ℝ) := by
  rw [show (24/1:ℝ) = 2^4*(3/2) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logD24_scaled.1,log_two_bounds.1]
  · linarith only [logD24_scaled.2,log_two_bounds.2]

private theorem logD30_scaled : (628608659422/1000000000000:ℝ) ≤ Real.log (15/8) ∧
    Real.log (15/8) ≤ (628608659423/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logD30 : (3401197381660/1000000000000:ℝ) ≤ Real.log (30/1) ∧
    Real.log (30/1) ≤ (3401197381665/1000000000000:ℝ) := by
  rw [show (30/1:ℝ) = 2^4*(15/8) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logD30_scaled.1,log_two_bounds.1]
  · linarith only [logD30_scaled.2,log_two_bounds.2]

private theorem logD32_scaled : (0/1000000000000:ℝ) ≤ Real.log (1/1) ∧
    Real.log (1/1) ≤ (0/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logD32 : (3465735902797/1000000000000:ℝ) ≤ Real.log (32/1) ∧
    Real.log (32/1) ≤ (3465735902802/1000000000000:ℝ) := by
  rw [show (32/1:ℝ) = 2^5*(1/1) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logD32_scaled.1,log_two_bounds.1]
  · linarith only [logD32_scaled.2,log_two_bounds.2]

private theorem logD36_scaled : (117783035656/1000000000000:ℝ) ≤ Real.log (9/8) ∧
    Real.log (9/8) ≤ (117783035657/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logD36 : (3583518938454/1000000000000:ℝ) ≤ Real.log (36/1) ∧
    Real.log (36/1) ≤ (3583518938459/1000000000000:ℝ) := by
  rw [show (36/1:ℝ) = 2^5*(9/8) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logD36_scaled.1,log_two_bounds.1]
  · linarith only [logD36_scaled.2,log_two_bounds.2]

private theorem logD40_scaled : (223143551314/1000000000000:ℝ) ≤ Real.log (5/4) ∧
    Real.log (5/4) ≤ (223143551315/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logD40 : (3688879454111/1000000000000:ℝ) ≤ Real.log (40/1) ∧
    Real.log (40/1) ≤ (3688879454116/1000000000000:ℝ) := by
  rw [show (40/1:ℝ) = 2^5*(5/4) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logD40_scaled.1,log_two_bounds.1]
  · linarith only [logD40_scaled.2,log_two_bounds.2]

private theorem logD48_scaled : (405465108108/1000000000000:ℝ) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ (405465108109/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logD48 : (3871201010905/1000000000000:ℝ) ≤ Real.log (48/1) ∧
    Real.log (48/1) ≤ (3871201010910/1000000000000:ℝ) := by
  rw [show (48/1:ℝ) = 2^5*(3/2) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logD48_scaled.1,log_two_bounds.1]
  · linarith only [logD48_scaled.2,log_two_bounds.2]

private theorem logN_scaled_16 : (0/1000000000000:ℝ) ≤ Real.log (1/1) ∧
    Real.log (1/1) ≤ (0/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN_16 : (2772588722237/1000000000000:ℝ) ≤ Real.log (16/1) ∧
    Real.log (16/1) ≤ (2772588722242/1000000000000:ℝ) := by
  rw [show (16/1:ℝ) = 2^4*(1/1) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logN_scaled_16.1,log_two_bounds.1]
  · linarith only [logN_scaled_16.2,log_two_bounds.2]

private theorem logLower_scaled_16 : (326634259977/1000000000000:ℝ) ≤ Real.log (2772588722237/2000000000000) ∧
    Real.log (2772588722237/2000000000000) ≤ (326634259978/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logLower_16 : (1019781440535/1000000000000:ℝ) ≤ Real.log (2772588722237/1000000000000) ∧
    Real.log (2772588722237/1000000000000) ≤ (1019781440540/1000000000000:ℝ) := by
  rw [show (2772588722237/1000000000000:ℝ) = 2^1*(2772588722237/2000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logLower_scaled_16.1,log_two_bounds.1]
  · linarith only [logLower_scaled_16.2,log_two_bounds.2]

private theorem logUpper_scaled_16 : (326634259979/1000000000000:ℝ) ≤ Real.log (1386294361121/1000000000000) ∧
    Real.log (1386294361121/1000000000000) ≤ (326634259980/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logUpper_16 : (1019781440537/1000000000000:ℝ) ≤ Real.log (1386294361121/500000000000) ∧
    Real.log (1386294361121/500000000000) ≤ (1019781440542/1000000000000:ℝ) := by
  rw [show (1386294361121/500000000000:ℝ) = 2^1*(1386294361121/1000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logUpper_scaled_16.1,log_two_bounds.1]
  · linarith only [logUpper_scaled_16.2,log_two_bounds.2]

private theorem log_n_16 : (2772588722237/1000000000000:ℝ) ≤ Real.log 16 ∧ Real.log 16 ≤ (2772588722242/1000000000000:ℝ) := by
  simpa only [div_one] using logN_16

private theorem log_log_n_16 :
    (1019781440535/1000000000000:ℝ) ≤ Real.log (Real.log 16) ∧
      Real.log (Real.log 16) ≤ (1019781440542/1000000000000:ℝ) := by
  have hl : (0:ℝ) < 2772588722237/1000000000000 := by norm_num
  have hlow : (1019781440535/1000000000000:ℝ) ≤ Real.log (2772588722237/1000000000000) := by
    convert logLower_16.1 using 1 <;> norm_num
  have hhigh : Real.log (2772588722242/1000000000000) ≤ (1019781440542/1000000000000:ℝ) := by
    convert logUpper_16.2 using 1 <;> norm_num
  exact ⟨hlow.trans (Real.log_le_log hl log_n_16.1),
    (Real.log_le_log (hl.trans_le log_n_16.1) log_n_16.2).trans hhigh⟩

private theorem intervalNumeric_16 :
    Real.log (↑(6:ℕ):ℝ) * Real.log (Real.log (↑(16:ℕ):ℝ)) ≤
      (101734/100000:ℝ) * Real.log (↑(16:ℕ):ℝ) := by
  norm_num only [Nat.cast_ofNat]
  have hd := logD6.2
  rw [div_one] at hd
  calc
    _ ≤ _ := mul_le_mul hd log_log_n_16.2
      (Real.log_nonneg (by linarith only [log_n_16.1])) (by norm_num)
    _ ≤ _ := by
      apply le_trans ?_ (mul_le_mul_of_nonneg_left log_n_16.1 (by norm_num))
      norm_num

private theorem logN_scaled_24 : (405465108108/1000000000000:ℝ) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ (405465108109/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN_24 : (3178053830345/1000000000000:ℝ) ≤ Real.log (24/1) ∧
    Real.log (24/1) ≤ (3178053830350/1000000000000:ℝ) := by
  rw [show (24/1:ℝ) = 2^4*(3/2) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logN_scaled_24.1,log_two_bounds.1]
  · linarith only [logN_scaled_24.2,log_two_bounds.2]

private theorem logLower_scaled_24 : (463121825845/1000000000000:ℝ) ≤ Real.log (635610766069/400000000000) ∧
    Real.log (635610766069/400000000000) ≤ (463121825846/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logLower_24 : (1156269006403/1000000000000:ℝ) ≤ Real.log (635610766069/200000000000) ∧
    Real.log (635610766069/200000000000) ≤ (1156269006408/1000000000000:ℝ) := by
  rw [show (635610766069/200000000000:ℝ) = 2^1*(635610766069/400000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logLower_scaled_24.1,log_two_bounds.1]
  · linarith only [logLower_scaled_24.2,log_two_bounds.2]

private theorem logUpper_scaled_24 : (463121825847/1000000000000:ℝ) ≤ Real.log (63561076607/40000000000) ∧
    Real.log (63561076607/40000000000) ≤ (463121825848/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logUpper_24 : (1156269006405/1000000000000:ℝ) ≤ Real.log (63561076607/20000000000) ∧
    Real.log (63561076607/20000000000) ≤ (1156269006410/1000000000000:ℝ) := by
  rw [show (63561076607/20000000000:ℝ) = 2^1*(63561076607/40000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logUpper_scaled_24.1,log_two_bounds.1]
  · linarith only [logUpper_scaled_24.2,log_two_bounds.2]

private theorem log_n_24 : (3178053830345/1000000000000:ℝ) ≤ Real.log 24 ∧ Real.log 24 ≤ (3178053830350/1000000000000:ℝ) := by
  simpa only [div_one] using logN_24

private theorem log_log_n_24 :
    (1156269006403/1000000000000:ℝ) ≤ Real.log (Real.log 24) ∧
      Real.log (Real.log 24) ≤ (1156269006410/1000000000000:ℝ) := by
  have hl : (0:ℝ) < 3178053830345/1000000000000 := by norm_num
  have hlow : (1156269006403/1000000000000:ℝ) ≤ Real.log (3178053830345/1000000000000) := by
    convert logLower_24.1 using 1 <;> norm_num
  have hhigh : Real.log (3178053830350/1000000000000) ≤ (1156269006410/1000000000000:ℝ) := by
    convert logUpper_24.2 using 1 <;> norm_num
  exact ⟨hlow.trans (Real.log_le_log hl log_n_24.1),
    (Real.log_le_log (hl.trans_le log_n_24.1) log_n_24.2).trans hhigh⟩

private theorem intervalNumeric_24 :
    Real.log (↑(8:ℕ):ℝ) * Real.log (Real.log (↑(24:ℕ):ℝ)) ≤
      (101734/100000:ℝ) * Real.log (↑(24:ℕ):ℝ) := by
  norm_num only [Nat.cast_ofNat]
  have hd := logD8.2
  rw [div_one] at hd
  calc
    _ ≤ _ := mul_le_mul hd log_log_n_24.2
      (Real.log_nonneg (by linarith only [log_n_24.1])) (by norm_num)
    _ ≤ _ := by
      apply le_trans ?_ (mul_le_mul_of_nonneg_left log_n_24.1 (by norm_num))
      norm_num

private theorem logN_scaled_36 : (117783035656/1000000000000:ℝ) ≤ Real.log (9/8) ∧
    Real.log (9/8) ≤ (117783035657/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN_36 : (3583518938454/1000000000000:ℝ) ≤ Real.log (36/1) ∧
    Real.log (36/1) ≤ (3583518938459/1000000000000:ℝ) := by
  rw [show (36/1:ℝ) = 2^5*(9/8) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logN_scaled_36.1,log_two_bounds.1]
  · linarith only [logN_scaled_36.2,log_two_bounds.2]

private theorem logLower_scaled_36 : (583198080782/1000000000000:ℝ) ≤ Real.log (1791759469227/1000000000000) ∧
    Real.log (1791759469227/1000000000000) ≤ (583198080783/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logLower_36 : (1276345261340/1000000000000:ℝ) ≤ Real.log (1791759469227/500000000000) ∧
    Real.log (1791759469227/500000000000) ≤ (1276345261345/1000000000000:ℝ) := by
  rw [show (1791759469227/500000000000:ℝ) = 2^1*(1791759469227/1000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logLower_scaled_36.1,log_two_bounds.1]
  · linarith only [logLower_scaled_36.2,log_two_bounds.2]

private theorem logUpper_scaled_36 : (583198080783/1000000000000:ℝ) ≤ Real.log (3583518938459/2000000000000) ∧
    Real.log (3583518938459/2000000000000) ≤ (583198080784/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logUpper_36 : (1276345261341/1000000000000:ℝ) ≤ Real.log (3583518938459/1000000000000) ∧
    Real.log (3583518938459/1000000000000) ≤ (1276345261346/1000000000000:ℝ) := by
  rw [show (3583518938459/1000000000000:ℝ) = 2^1*(3583518938459/2000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logUpper_scaled_36.1,log_two_bounds.1]
  · linarith only [logUpper_scaled_36.2,log_two_bounds.2]

private theorem log_n_36 : (3583518938454/1000000000000:ℝ) ≤ Real.log 36 ∧ Real.log 36 ≤ (3583518938459/1000000000000:ℝ) := by
  simpa only [div_one] using logN_36

private theorem log_log_n_36 :
    (1276345261340/1000000000000:ℝ) ≤ Real.log (Real.log 36) ∧
      Real.log (Real.log 36) ≤ (1276345261346/1000000000000:ℝ) := by
  have hl : (0:ℝ) < 3583518938454/1000000000000 := by norm_num
  have hlow : (1276345261340/1000000000000:ℝ) ≤ Real.log (3583518938454/1000000000000) := by
    convert logLower_36.1 using 1 <;> norm_num
  have hhigh : Real.log (3583518938459/1000000000000) ≤ (1276345261346/1000000000000:ℝ) := by
    convert logUpper_36.2 using 1 <;> norm_num
  exact ⟨hlow.trans (Real.log_le_log hl log_n_36.1),
    (Real.log_le_log (hl.trans_le log_n_36.1) log_n_36.2).trans hhigh⟩

private theorem intervalNumeric_36 :
    Real.log (↑(9:ℕ):ℝ) * Real.log (Real.log (↑(36:ℕ):ℝ)) ≤
      (101734/100000:ℝ) * Real.log (↑(36:ℕ):ℝ) := by
  norm_num only [Nat.cast_ofNat]
  have hd := logD9.2
  rw [div_one] at hd
  calc
    _ ≤ _ := mul_le_mul hd log_log_n_36.2
      (Real.log_nonneg (by linarith only [log_n_36.1])) (by norm_num)
    _ ≤ _ := by
      apply le_trans ?_ (mul_le_mul_of_nonneg_left log_n_36.1 (by norm_num))
      norm_num

private theorem logN_scaled_48 : (405465108108/1000000000000:ℝ) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ (405465108109/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN_48 : (3871201010905/1000000000000:ℝ) ≤ Real.log (48/1) ∧
    Real.log (48/1) ≤ (3871201010910/1000000000000:ℝ) := by
  rw [show (48/1:ℝ) = 2^5*(3/2) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logN_scaled_48.1,log_two_bounds.1]
  · linarith only [logN_scaled_48.2,log_two_bounds.2]

private theorem logLower_scaled_48 : (660417617071/1000000000000:ℝ) ≤ Real.log (774240202181/400000000000) ∧
    Real.log (774240202181/400000000000) ≤ (660417617072/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logLower_48 : (1353564797629/1000000000000:ℝ) ≤ Real.log (774240202181/200000000000) ∧
    Real.log (774240202181/200000000000) ≤ (1353564797634/1000000000000:ℝ) := by
  rw [show (774240202181/200000000000:ℝ) = 2^1*(774240202181/400000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logLower_scaled_48.1,log_two_bounds.1]
  · linarith only [logLower_scaled_48.2,log_two_bounds.2]

private theorem logUpper_scaled_48 : (660417617073/1000000000000:ℝ) ≤ Real.log (387120101091/200000000000) ∧
    Real.log (387120101091/200000000000) ≤ (660417617074/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logUpper_48 : (1353564797631/1000000000000:ℝ) ≤ Real.log (387120101091/100000000000) ∧
    Real.log (387120101091/100000000000) ≤ (1353564797636/1000000000000:ℝ) := by
  rw [show (387120101091/100000000000:ℝ) = 2^1*(387120101091/200000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logUpper_scaled_48.1,log_two_bounds.1]
  · linarith only [logUpper_scaled_48.2,log_two_bounds.2]

private theorem log_n_48 : (3871201010905/1000000000000:ℝ) ≤ Real.log 48 ∧ Real.log 48 ≤ (3871201010910/1000000000000:ℝ) := by
  simpa only [div_one] using logN_48

private theorem log_log_n_48 :
    (1353564797629/1000000000000:ℝ) ≤ Real.log (Real.log 48) ∧
      Real.log (Real.log 48) ≤ (1353564797636/1000000000000:ℝ) := by
  have hl : (0:ℝ) < 3871201010905/1000000000000 := by norm_num
  have hlow : (1353564797629/1000000000000:ℝ) ≤ Real.log (3871201010905/1000000000000) := by
    convert logLower_48.1 using 1 <;> norm_num
  have hhigh : Real.log (3871201010910/1000000000000) ≤ (1353564797636/1000000000000:ℝ) := by
    convert logUpper_48.2 using 1 <;> norm_num
  exact ⟨hlow.trans (Real.log_le_log hl log_n_48.1),
    (Real.log_le_log (hl.trans_le log_n_48.1) log_n_48.2).trans hhigh⟩

private theorem intervalNumeric_48 :
    Real.log (↑(10:ℕ):ℝ) * Real.log (Real.log (↑(48:ℕ):ℝ)) ≤
      (101734/100000:ℝ) * Real.log (↑(48:ℕ):ℝ) := by
  norm_num only [Nat.cast_ofNat]
  have hd := logD10.2
  rw [div_one] at hd
  calc
    _ ≤ _ := mul_le_mul hd log_log_n_48.2
      (Real.log_nonneg (by linarith only [log_n_48.1])) (by norm_num)
    _ ≤ _ := by
      apply le_trans ?_ (mul_le_mul_of_nonneg_left log_n_48.1 (by norm_num))
      norm_num

private theorem logN_scaled_60 : (628608659422/1000000000000:ℝ) ≤ Real.log (15/8) ∧
    Real.log (15/8) ≤ (628608659423/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN_60 : (4094344562220/1000000000000:ℝ) ≤ Real.log (60/1) ∧
    Real.log (60/1) ≤ (4094344562225/1000000000000:ℝ) := by
  rw [show (60/1:ℝ) = 2^5*(15/8) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logN_scaled_60.1,log_two_bounds.1]
  · linarith only [logN_scaled_60.2,log_two_bounds.2]

private theorem logLower_scaled_60 : (23312285308/1000000000000:ℝ) ≤ Real.log (204717228111/200000000000) ∧
    Real.log (204717228111/200000000000) ≤ (23312285309/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logLower_60 : (1409606646426/1000000000000:ℝ) ≤ Real.log (204717228111/50000000000) ∧
    Real.log (204717228111/50000000000) ≤ (1409606646431/1000000000000:ℝ) := by
  rw [show (204717228111/50000000000:ℝ) = 2^2*(204717228111/200000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logLower_scaled_60.1,log_two_bounds.1]
  · linarith only [logLower_scaled_60.2,log_two_bounds.2]

private theorem logUpper_scaled_60 : (23312285309/1000000000000:ℝ) ≤ Real.log (163773782489/160000000000) ∧
    Real.log (163773782489/160000000000) ≤ (23312285310/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logUpper_60 : (1409606646427/1000000000000:ℝ) ≤ Real.log (163773782489/40000000000) ∧
    Real.log (163773782489/40000000000) ≤ (1409606646432/1000000000000:ℝ) := by
  rw [show (163773782489/40000000000:ℝ) = 2^2*(163773782489/160000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logUpper_scaled_60.1,log_two_bounds.1]
  · linarith only [logUpper_scaled_60.2,log_two_bounds.2]

private theorem log_n_60 : (4094344562220/1000000000000:ℝ) ≤ Real.log 60 ∧ Real.log 60 ≤ (4094344562225/1000000000000:ℝ) := by
  simpa only [div_one] using logN_60

private theorem log_log_n_60 :
    (1409606646426/1000000000000:ℝ) ≤ Real.log (Real.log 60) ∧
      Real.log (Real.log 60) ≤ (1409606646432/1000000000000:ℝ) := by
  have hl : (0:ℝ) < 4094344562220/1000000000000 := by norm_num
  have hlow : (1409606646426/1000000000000:ℝ) ≤ Real.log (4094344562220/1000000000000) := by
    convert logLower_60.1 using 1 <;> norm_num
  have hhigh : Real.log (4094344562225/1000000000000) ≤ (1409606646432/1000000000000:ℝ) := by
    convert logUpper_60.2 using 1 <;> norm_num
  exact ⟨hlow.trans (Real.log_le_log hl log_n_60.1),
    (Real.log_le_log (hl.trans_le log_n_60.1) log_n_60.2).trans hhigh⟩

private theorem intervalNumeric_60 :
    Real.log (↑(12:ℕ):ℝ) * Real.log (Real.log (↑(60:ℕ):ℝ)) ≤
      (101734/100000:ℝ) * Real.log (↑(60:ℕ):ℝ) := by
  norm_num only [Nat.cast_ofNat]
  have hd := logD12.2
  rw [div_one] at hd
  calc
    _ ≤ _ := mul_le_mul hd log_log_n_60.2
      (Real.log_nonneg (by linarith only [log_n_60.1])) (by norm_num)
    _ ≤ _ := by
      apply le_trans ?_ (mul_le_mul_of_nonneg_left log_n_60.1 (by norm_num))
      norm_num

private theorem logN_scaled_120 : (628608659422/1000000000000:ℝ) ≤ Real.log (15/8) ∧
    Real.log (15/8) ≤ (628608659423/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN_120 : (4787491742780/1000000000000:ℝ) ≤ Real.log (120/1) ∧
    Real.log (120/1) ≤ (4787491742785/1000000000000:ℝ) := by
  rw [show (120/1:ℝ) = 2^6*(15/8) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logN_scaled_120.1,log_two_bounds.1]
  · linarith only [logN_scaled_120.2,log_two_bounds.2]

private theorem logLower_scaled_120 : (179712268639/1000000000000:ℝ) ≤ Real.log (239374587139/200000000000) ∧
    Real.log (239374587139/200000000000) ≤ (179712268640/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logLower_120 : (1566006629757/1000000000000:ℝ) ≤ Real.log (239374587139/50000000000) ∧
    Real.log (239374587139/50000000000) ≤ (1566006629762/1000000000000:ℝ) := by
  rw [show (239374587139/50000000000:ℝ) = 2^2*(239374587139/200000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logLower_scaled_120.1,log_two_bounds.1]
  · linarith only [logLower_scaled_120.2,log_two_bounds.2]

private theorem logUpper_scaled_120 : (179712268640/1000000000000:ℝ) ≤ Real.log (957498348557/800000000000) ∧
    Real.log (957498348557/800000000000) ≤ (179712268641/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logUpper_120 : (1566006629758/1000000000000:ℝ) ≤ Real.log (957498348557/200000000000) ∧
    Real.log (957498348557/200000000000) ≤ (1566006629763/1000000000000:ℝ) := by
  rw [show (957498348557/200000000000:ℝ) = 2^2*(957498348557/800000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logUpper_scaled_120.1,log_two_bounds.1]
  · linarith only [logUpper_scaled_120.2,log_two_bounds.2]

private theorem log_n_120 : (4787491742780/1000000000000:ℝ) ≤ Real.log 120 ∧ Real.log 120 ≤ (4787491742785/1000000000000:ℝ) := by
  simpa only [div_one] using logN_120

private theorem log_log_n_120 :
    (1566006629757/1000000000000:ℝ) ≤ Real.log (Real.log 120) ∧
      Real.log (Real.log 120) ≤ (1566006629763/1000000000000:ℝ) := by
  have hl : (0:ℝ) < 4787491742780/1000000000000 := by norm_num
  have hlow : (1566006629757/1000000000000:ℝ) ≤ Real.log (4787491742780/1000000000000) := by
    convert logLower_120.1 using 1 <;> norm_num
  have hhigh : Real.log (4787491742785/1000000000000) ≤ (1566006629763/1000000000000:ℝ) := by
    convert logUpper_120.2 using 1 <;> norm_num
  exact ⟨hlow.trans (Real.log_le_log hl log_n_120.1),
    (Real.log_le_log (hl.trans_le log_n_120.1) log_n_120.2).trans hhigh⟩

private theorem intervalNumeric_120 :
    Real.log (↑(16:ℕ):ℝ) * Real.log (Real.log (↑(120:ℕ):ℝ)) ≤
      (101734/100000:ℝ) * Real.log (↑(120:ℕ):ℝ) := by
  norm_num only [Nat.cast_ofNat]
  have hd := logD16.2
  rw [div_one] at hd
  calc
    _ ≤ _ := mul_le_mul hd log_log_n_120.2
      (Real.log_nonneg (by linarith only [log_n_120.1])) (by norm_num)
    _ ≤ _ := by
      apply le_trans ?_ (mul_le_mul_of_nonneg_left log_n_120.1 (by norm_num))
      norm_num

private theorem logN_scaled_180 : (340926586970/1000000000000:ℝ) ≤ Real.log (45/32) ∧
    Real.log (45/32) ≤ (340926586971/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN_180 : (5192956850888/1000000000000:ℝ) ≤ Real.log (180/1) ∧
    Real.log (180/1) ≤ (5192956850893/1000000000000:ℝ) := by
  rw [show (180/1:ℝ) = 2^7*(45/32) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logN_scaled_180.1,log_two_bounds.1]
  · linarith only [logN_scaled_180.2,log_two_bounds.2]

private theorem logLower_scaled_180 : (261008894616/1000000000000:ℝ) ≤ Real.log (649119606361/500000000000) ∧
    Real.log (649119606361/500000000000) ≤ (261008894617/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logLower_180 : (1647303255734/1000000000000:ℝ) ≤ Real.log (649119606361/125000000000) ∧
    Real.log (649119606361/125000000000) ≤ (1647303255739/1000000000000:ℝ) := by
  rw [show (649119606361/125000000000:ℝ) = 2^2*(649119606361/500000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logLower_scaled_180.1,log_two_bounds.1]
  · linarith only [logLower_scaled_180.2,log_two_bounds.2]

private theorem logUpper_scaled_180 : (261008894617/1000000000000:ℝ) ≤ Real.log (5192956850893/4000000000000) ∧
    Real.log (5192956850893/4000000000000) ≤ (261008894618/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logUpper_180 : (1647303255735/1000000000000:ℝ) ≤ Real.log (5192956850893/1000000000000) ∧
    Real.log (5192956850893/1000000000000) ≤ (1647303255740/1000000000000:ℝ) := by
  rw [show (5192956850893/1000000000000:ℝ) = 2^2*(5192956850893/4000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logUpper_scaled_180.1,log_two_bounds.1]
  · linarith only [logUpper_scaled_180.2,log_two_bounds.2]

private theorem log_n_180 : (5192956850888/1000000000000:ℝ) ≤ Real.log 180 ∧ Real.log 180 ≤ (5192956850893/1000000000000:ℝ) := by
  simpa only [div_one] using logN_180

private theorem log_log_n_180 :
    (1647303255734/1000000000000:ℝ) ≤ Real.log (Real.log 180) ∧
      Real.log (Real.log 180) ≤ (1647303255740/1000000000000:ℝ) := by
  have hl : (0:ℝ) < 5192956850888/1000000000000 := by norm_num
  have hlow : (1647303255734/1000000000000:ℝ) ≤ Real.log (5192956850888/1000000000000) := by
    convert logLower_180.1 using 1 <;> norm_num
  have hhigh : Real.log (5192956850893/1000000000000) ≤ (1647303255740/1000000000000:ℝ) := by
    convert logUpper_180.2 using 1 <;> norm_num
  exact ⟨hlow.trans (Real.log_le_log hl log_n_180.1),
    (Real.log_le_log (hl.trans_le log_n_180.1) log_n_180.2).trans hhigh⟩

private theorem intervalNumeric_180 :
    Real.log (↑(18:ℕ):ℝ) * Real.log (Real.log (↑(180:ℕ):ℝ)) ≤
      (101734/100000:ℝ) * Real.log (↑(180:ℕ):ℝ) := by
  norm_num only [Nat.cast_ofNat]
  have hd := logD18.2
  rw [div_one] at hd
  calc
    _ ≤ _ := mul_le_mul hd log_log_n_180.2
      (Real.log_nonneg (by linarith only [log_n_180.1])) (by norm_num)
    _ ≤ _ := by
      apply le_trans ?_ (mul_le_mul_of_nonneg_left log_n_180.1 (by norm_num))
      norm_num

private theorem logN_scaled_240 : (628608659422/1000000000000:ℝ) ≤ Real.log (15/8) ∧
    Real.log (15/8) ≤ (628608659423/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN_240 : (5480638923339/1000000000000:ℝ) ≤ Real.log (240/1) ∧
    Real.log (240/1) ≤ (5480638923344/1000000000000:ℝ) := by
  rw [show (240/1:ℝ) = 2^7*(15/8) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logN_scaled_240.1,log_two_bounds.1]
  · linarith only [logN_scaled_240.2,log_two_bounds.2]

private theorem logLower_scaled_240 : (314927324893/1000000000000:ℝ) ≤ Real.log (5480638923339/4000000000000) ∧
    Real.log (5480638923339/4000000000000) ≤ (314927324894/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logLower_240 : (1701221686011/1000000000000:ℝ) ≤ Real.log (5480638923339/1000000000000) ∧
    Real.log (5480638923339/1000000000000) ≤ (1701221686016/1000000000000:ℝ) := by
  rw [show (5480638923339/1000000000000:ℝ) = 2^2*(5480638923339/4000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logLower_scaled_240.1,log_two_bounds.1]
  · linarith only [logLower_scaled_240.2,log_two_bounds.2]

private theorem logUpper_scaled_240 : (314927324894/1000000000000:ℝ) ≤ Real.log (342539932709/250000000000) ∧
    Real.log (342539932709/250000000000) ≤ (314927324895/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logUpper_240 : (1701221686012/1000000000000:ℝ) ≤ Real.log (342539932709/62500000000) ∧
    Real.log (342539932709/62500000000) ≤ (1701221686017/1000000000000:ℝ) := by
  rw [show (342539932709/62500000000:ℝ) = 2^2*(342539932709/250000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logUpper_scaled_240.1,log_two_bounds.1]
  · linarith only [logUpper_scaled_240.2,log_two_bounds.2]

private theorem log_n_240 : (5480638923339/1000000000000:ℝ) ≤ Real.log 240 ∧ Real.log 240 ≤ (5480638923344/1000000000000:ℝ) := by
  simpa only [div_one] using logN_240

private theorem log_log_n_240 :
    (1701221686011/1000000000000:ℝ) ≤ Real.log (Real.log 240) ∧
      Real.log (Real.log 240) ≤ (1701221686017/1000000000000:ℝ) := by
  have hl : (0:ℝ) < 5480638923339/1000000000000 := by norm_num
  have hlow : (1701221686011/1000000000000:ℝ) ≤ Real.log (5480638923339/1000000000000) := by
    convert logLower_240.1 using 1 <;> norm_num
  have hhigh : Real.log (5480638923344/1000000000000) ≤ (1701221686017/1000000000000:ℝ) := by
    convert logUpper_240.2 using 1 <;> norm_num
  exact ⟨hlow.trans (Real.log_le_log hl log_n_240.1),
    (Real.log_le_log (hl.trans_le log_n_240.1) log_n_240.2).trans hhigh⟩

private theorem intervalNumeric_240 :
    Real.log (↑(20:ℕ):ℝ) * Real.log (Real.log (↑(240:ℕ):ℝ)) ≤
      (101734/100000:ℝ) * Real.log (↑(240:ℕ):ℝ) := by
  norm_num only [Nat.cast_ofNat]
  have hd := logD20.2
  rw [div_one] at hd
  calc
    _ ≤ _ := mul_le_mul hd log_log_n_240.2
      (Real.log_nonneg (by linarith only [log_n_240.1])) (by norm_num)
    _ ≤ _ := by
      apply le_trans ?_ (mul_le_mul_of_nonneg_left log_n_240.1 (by norm_num))
      norm_num

private theorem logN_scaled_360 : (340926586970/1000000000000:ℝ) ≤ Real.log (45/32) ∧
    Real.log (45/32) ≤ (340926586971/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN_360 : (5886104031448/1000000000000:ℝ) ≤ Real.log (360/1) ∧
    Real.log (360/1) ≤ (5886104031453/1000000000000:ℝ) := by
  rw [show (360/1:ℝ) = 2^8*(45/32) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logN_scaled_360.1,log_two_bounds.1]
  · linarith only [logN_scaled_360.2,log_two_bounds.2]

private theorem logLower_scaled_360 : (386299962923/1000000000000:ℝ) ≤ Real.log (735763003931/500000000000) ∧
    Real.log (735763003931/500000000000) ≤ (386299962924/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logLower_360 : (1772594324041/1000000000000:ℝ) ≤ Real.log (735763003931/125000000000) ∧
    Real.log (735763003931/125000000000) ≤ (1772594324046/1000000000000:ℝ) := by
  rw [show (735763003931/125000000000:ℝ) = 2^2*(735763003931/500000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logLower_scaled_360.1,log_two_bounds.1]
  · linarith only [logLower_scaled_360.2,log_two_bounds.2]

private theorem logUpper_scaled_360 : (386299962924/1000000000000:ℝ) ≤ Real.log (5886104031453/4000000000000) ∧
    Real.log (5886104031453/4000000000000) ≤ (386299962925/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logUpper_360 : (1772594324041/1000000000000:ℝ) ≤ Real.log (5886104031453/1000000000000) ∧
    Real.log (5886104031453/1000000000000) ≤ (1772594324046/1000000000000:ℝ) := by
  rw [show (5886104031453/1000000000000:ℝ) = 2^2*(5886104031453/4000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logUpper_scaled_360.1,log_two_bounds.1]
  · linarith only [logUpper_scaled_360.2,log_two_bounds.2]

private theorem log_n_360 : (5886104031448/1000000000000:ℝ) ≤ Real.log 360 ∧ Real.log 360 ≤ (5886104031453/1000000000000:ℝ) := by
  simpa only [div_one] using logN_360

private theorem log_log_n_360 :
    (1772594324041/1000000000000:ℝ) ≤ Real.log (Real.log 360) ∧
      Real.log (Real.log 360) ≤ (1772594324046/1000000000000:ℝ) := by
  have hl : (0:ℝ) < 5886104031448/1000000000000 := by norm_num
  have hlow : (1772594324041/1000000000000:ℝ) ≤ Real.log (5886104031448/1000000000000) := by
    convert logLower_360.1 using 1 <;> norm_num
  have hhigh : Real.log (5886104031453/1000000000000) ≤ (1772594324046/1000000000000:ℝ) := by
    convert logUpper_360.2 using 1 <;> norm_num
  exact ⟨hlow.trans (Real.log_le_log hl log_n_360.1),
    (Real.log_le_log (hl.trans_le log_n_360.1) log_n_360.2).trans hhigh⟩

private theorem intervalNumeric_360 :
    Real.log (↑(24:ℕ):ℝ) * Real.log (Real.log (↑(360:ℕ):ℝ)) ≤
      (101734/100000:ℝ) * Real.log (↑(360:ℕ):ℝ) := by
  norm_num only [Nat.cast_ofNat]
  have hd := logD24.2
  rw [div_one] at hd
  calc
    _ ≤ _ := mul_le_mul hd log_log_n_360.2
      (Real.log_nonneg (by linarith only [log_n_360.1])) (by norm_num)
    _ ≤ _ := by
      apply le_trans ?_ (mul_le_mul_of_nonneg_left log_n_360.1 (by norm_num))
      norm_num

private theorem logN_scaled_720 : (340926586970/1000000000000:ℝ) ≤ Real.log (45/32) ∧
    Real.log (45/32) ≤ (340926586971/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN_720 : (6579251212008/1000000000000:ℝ) ≤ Real.log (720/1) ∧
    Real.log (720/1) ≤ (6579251212013/1000000000000:ℝ) := by
  rw [show (720/1:ℝ) = 2^9*(45/32) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logN_scaled_720.1,log_two_bounds.1]
  · linarith only [logN_scaled_720.2,log_two_bounds.2]

private theorem logLower_scaled_720 : (497626580174/1000000000000:ℝ) ≤ Real.log (822406401501/500000000000) ∧
    Real.log (822406401501/500000000000) ≤ (497626580175/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logLower_720 : (1883920941292/1000000000000:ℝ) ≤ Real.log (822406401501/125000000000) ∧
    Real.log (822406401501/125000000000) ≤ (1883920941297/1000000000000:ℝ) := by
  rw [show (822406401501/125000000000:ℝ) = 2^2*(822406401501/500000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logLower_scaled_720.1,log_two_bounds.1]
  · linarith only [logLower_scaled_720.2,log_two_bounds.2]

private theorem logUpper_scaled_720 : (497626580175/1000000000000:ℝ) ≤ Real.log (6579251212013/4000000000000) ∧
    Real.log (6579251212013/4000000000000) ≤ (497626580176/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logUpper_720 : (1883920941293/1000000000000:ℝ) ≤ Real.log (6579251212013/1000000000000) ∧
    Real.log (6579251212013/1000000000000) ≤ (1883920941298/1000000000000:ℝ) := by
  rw [show (6579251212013/1000000000000:ℝ) = 2^2*(6579251212013/4000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logUpper_scaled_720.1,log_two_bounds.1]
  · linarith only [logUpper_scaled_720.2,log_two_bounds.2]

private theorem log_n_720 : (6579251212008/1000000000000:ℝ) ≤ Real.log 720 ∧ Real.log 720 ≤ (6579251212013/1000000000000:ℝ) := by
  simpa only [div_one] using logN_720

private theorem log_log_n_720 :
    (1883920941292/1000000000000:ℝ) ≤ Real.log (Real.log 720) ∧
      Real.log (Real.log 720) ≤ (1883920941298/1000000000000:ℝ) := by
  have hl : (0:ℝ) < 6579251212008/1000000000000 := by norm_num
  have hlow : (1883920941292/1000000000000:ℝ) ≤ Real.log (6579251212008/1000000000000) := by
    convert logLower_720.1 using 1 <;> norm_num
  have hhigh : Real.log (6579251212013/1000000000000) ≤ (1883920941298/1000000000000:ℝ) := by
    convert logUpper_720.2 using 1 <;> norm_num
  exact ⟨hlow.trans (Real.log_le_log hl log_n_720.1),
    (Real.log_le_log (hl.trans_le log_n_720.1) log_n_720.2).trans hhigh⟩

private theorem intervalNumeric_720 :
    Real.log (↑(30:ℕ):ℝ) * Real.log (Real.log (↑(720:ℕ):ℝ)) ≤
      (101734/100000:ℝ) * Real.log (↑(720:ℕ):ℝ) := by
  norm_num only [Nat.cast_ofNat]
  have hd := logD30.2
  rw [div_one] at hd
  calc
    _ ≤ _ := mul_le_mul hd log_log_n_720.2
      (Real.log_nonneg (by linarith only [log_n_720.1])) (by norm_num)
    _ ≤ _ := by
      apply le_trans ?_ (mul_le_mul_of_nonneg_left log_n_720.1 (by norm_num))
      norm_num

private theorem logN_scaled_840 : (495077266797/1000000000000:ℝ) ≤ Real.log (105/64) ∧
    Real.log (105/64) ≤ (495077266798/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN_840 : (6733401891835/1000000000000:ℝ) ≤ Real.log (840/1) ∧
    Real.log (840/1) ≤ (6733401891840/1000000000000:ℝ) := by
  rw [show (840/1:ℝ) = 2^9*(105/64) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logN_scaled_840.1,log_two_bounds.1]
  · linarith only [logN_scaled_840.2,log_two_bounds.2]

private theorem logLower_scaled_840 : (520786136523/1000000000000:ℝ) ≤ Real.log (1346680378367/800000000000) ∧
    Real.log (1346680378367/800000000000) ≤ (520786136524/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logLower_840 : (1907080497640/1000000000000:ℝ) ≤ Real.log (1346680378367/200000000000) ∧
    Real.log (1346680378367/200000000000) ≤ (1907080497645/1000000000000:ℝ) := by
  rw [show (1346680378367/200000000000:ℝ) = 2^2*(1346680378367/800000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logLower_scaled_840.1,log_two_bounds.1]
  · linarith only [logLower_scaled_840.2,log_two_bounds.2]

private theorem logUpper_scaled_840 : (520786136523/1000000000000:ℝ) ≤ Real.log (1315117557/781250000) ∧
    Real.log (1315117557/781250000) ≤ (520786136524/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logUpper_840 : (1907080497641/1000000000000:ℝ) ≤ Real.log (1315117557/195312500) ∧
    Real.log (1315117557/195312500) ≤ (1907080497646/1000000000000:ℝ) := by
  rw [show (1315117557/195312500:ℝ) = 2^2*(1315117557/781250000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logUpper_scaled_840.1,log_two_bounds.1]
  · linarith only [logUpper_scaled_840.2,log_two_bounds.2]

private theorem log_n_840 : (6733401891835/1000000000000:ℝ) ≤ Real.log 840 ∧ Real.log 840 ≤ (6733401891840/1000000000000:ℝ) := by
  simpa only [div_one] using logN_840

private theorem log_log_n_840 :
    (1907080497640/1000000000000:ℝ) ≤ Real.log (Real.log 840) ∧
      Real.log (Real.log 840) ≤ (1907080497646/1000000000000:ℝ) := by
  have hl : (0:ℝ) < 6733401891835/1000000000000 := by norm_num
  have hlow : (1907080497640/1000000000000:ℝ) ≤ Real.log (6733401891835/1000000000000) := by
    convert logLower_840.1 using 1 <;> norm_num
  have hhigh : Real.log (6733401891840/1000000000000) ≤ (1907080497646/1000000000000:ℝ) := by
    convert logUpper_840.2 using 1 <;> norm_num
  exact ⟨hlow.trans (Real.log_le_log hl log_n_840.1),
    (Real.log_le_log (hl.trans_le log_n_840.1) log_n_840.2).trans hhigh⟩

private theorem intervalNumeric_840 :
    Real.log (↑(32:ℕ):ℝ) * Real.log (Real.log (↑(840:ℕ):ℝ)) ≤
      (101734/100000:ℝ) * Real.log (↑(840:ℕ):ℝ) := by
  norm_num only [Nat.cast_ofNat]
  have hd := logD32.2
  rw [div_one] at hd
  calc
    _ ≤ _ := mul_le_mul hd log_log_n_840.2
      (Real.log_nonneg (by linarith only [log_n_840.1])) (by norm_num)
    _ ≤ _ := by
      apply le_trans ?_ (mul_le_mul_of_nonneg_left log_n_840.1 (by norm_num))
      norm_num

private theorem logN_scaled_1260 : (207395194346/1000000000000:ℝ) ≤ Real.log (315/256) ∧
    Real.log (315/256) ≤ (207395194347/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN_1260 : (7138866999943/1000000000000:ℝ) ≤ Real.log (1260/1) ∧
    Real.log (1260/1) ≤ (7138866999948/1000000000000:ℝ) := by
  rw [show (1260/1:ℝ) = 2^10*(315/256) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logN_scaled_1260.1,log_two_bounds.1]
  · linarith only [logN_scaled_1260.2,log_two_bounds.2]

private theorem logLower_scaled_1260 : (579259719158/1000000000000:ℝ) ≤ Real.log (7138866999943/4000000000000) ∧
    Real.log (7138866999943/4000000000000) ≤ (579259719159/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logLower_1260 : (1965554080276/1000000000000:ℝ) ≤ Real.log (7138866999943/1000000000000) ∧
    Real.log (7138866999943/1000000000000) ≤ (1965554080281/1000000000000:ℝ) := by
  rw [show (7138866999943/1000000000000:ℝ) = 2^2*(7138866999943/4000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logLower_scaled_1260.1,log_two_bounds.1]
  · linarith only [logLower_scaled_1260.2,log_two_bounds.2]

private theorem logUpper_scaled_1260 : (579259719159/1000000000000:ℝ) ≤ Real.log (1784716749987/1000000000000) ∧
    Real.log (1784716749987/1000000000000) ≤ (579259719160/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logUpper_1260 : (1965554080277/1000000000000:ℝ) ≤ Real.log (1784716749987/250000000000) ∧
    Real.log (1784716749987/250000000000) ≤ (1965554080282/1000000000000:ℝ) := by
  rw [show (1784716749987/250000000000:ℝ) = 2^2*(1784716749987/1000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logUpper_scaled_1260.1,log_two_bounds.1]
  · linarith only [logUpper_scaled_1260.2,log_two_bounds.2]

private theorem log_n_1260 : (7138866999943/1000000000000:ℝ) ≤ Real.log 1260 ∧ Real.log 1260 ≤ (7138866999948/1000000000000:ℝ) := by
  simpa only [div_one] using logN_1260

private theorem log_log_n_1260 :
    (1965554080276/1000000000000:ℝ) ≤ Real.log (Real.log 1260) ∧
      Real.log (Real.log 1260) ≤ (1965554080282/1000000000000:ℝ) := by
  have hl : (0:ℝ) < 7138866999943/1000000000000 := by norm_num
  have hlow : (1965554080276/1000000000000:ℝ) ≤ Real.log (7138866999943/1000000000000) := by
    convert logLower_1260.1 using 1 <;> norm_num
  have hhigh : Real.log (7138866999948/1000000000000) ≤ (1965554080282/1000000000000:ℝ) := by
    convert logUpper_1260.2 using 1 <;> norm_num
  exact ⟨hlow.trans (Real.log_le_log hl log_n_1260.1),
    (Real.log_le_log (hl.trans_le log_n_1260.1) log_n_1260.2).trans hhigh⟩

private theorem intervalNumeric_1260 :
    Real.log (↑(36:ℕ):ℝ) * Real.log (Real.log (↑(1260:ℕ):ℝ)) ≤
      (101734/100000:ℝ) * Real.log (↑(1260:ℕ):ℝ) := by
  norm_num only [Nat.cast_ofNat]
  have hd := logD36.2
  rw [div_one] at hd
  calc
    _ ≤ _ := mul_le_mul hd log_log_n_1260.2
      (Real.log_nonneg (by linarith only [log_n_1260.1])) (by norm_num)
    _ ≤ _ := by
      apply le_trans ?_ (mul_le_mul_of_nonneg_left log_n_1260.1 (by norm_num))
      norm_num

private theorem logN_scaled_1680 : (495077266797/1000000000000:ℝ) ≤ Real.log (105/64) ∧
    Real.log (105/64) ≤ (495077266798/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN_1680 : (7426549072395/1000000000000:ℝ) ≤ Real.log (1680/1) ∧
    Real.log (1680/1) ≤ (7426549072400/1000000000000:ℝ) := by
  rw [show (1680/1:ℝ) = 2^10*(105/64) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logN_scaled_1680.1,log_two_bounds.1]
  · linarith only [logN_scaled_1680.2,log_two_bounds.2]

private theorem logLower_scaled_1680 : (618766931087/1000000000000:ℝ) ≤ Real.log (1485309814479/800000000000) ∧
    Real.log (1485309814479/800000000000) ≤ (618766931088/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logLower_1680 : (2005061292205/1000000000000:ℝ) ≤ Real.log (1485309814479/200000000000) ∧
    Real.log (1485309814479/200000000000) ≤ (2005061292210/1000000000000:ℝ) := by
  rw [show (1485309814479/200000000000:ℝ) = 2^2*(1485309814479/800000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logLower_scaled_1680.1,log_two_bounds.1]
  · linarith only [logLower_scaled_1680.2,log_two_bounds.2]

private theorem logUpper_scaled_1680 : (618766931088/1000000000000:ℝ) ≤ Real.log (18566372681/10000000000) ∧
    Real.log (18566372681/10000000000) ≤ (618766931089/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logUpper_1680 : (2005061292206/1000000000000:ℝ) ≤ Real.log (18566372681/2500000000) ∧
    Real.log (18566372681/2500000000) ≤ (2005061292211/1000000000000:ℝ) := by
  rw [show (18566372681/2500000000:ℝ) = 2^2*(18566372681/10000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logUpper_scaled_1680.1,log_two_bounds.1]
  · linarith only [logUpper_scaled_1680.2,log_two_bounds.2]

private theorem log_n_1680 : (7426549072395/1000000000000:ℝ) ≤ Real.log 1680 ∧ Real.log 1680 ≤ (7426549072400/1000000000000:ℝ) := by
  simpa only [div_one] using logN_1680

private theorem log_log_n_1680 :
    (2005061292205/1000000000000:ℝ) ≤ Real.log (Real.log 1680) ∧
      Real.log (Real.log 1680) ≤ (2005061292211/1000000000000:ℝ) := by
  have hl : (0:ℝ) < 7426549072395/1000000000000 := by norm_num
  have hlow : (2005061292205/1000000000000:ℝ) ≤ Real.log (7426549072395/1000000000000) := by
    convert logLower_1680.1 using 1 <;> norm_num
  have hhigh : Real.log (7426549072400/1000000000000) ≤ (2005061292211/1000000000000:ℝ) := by
    convert logUpper_1680.2 using 1 <;> norm_num
  exact ⟨hlow.trans (Real.log_le_log hl log_n_1680.1),
    (Real.log_le_log (hl.trans_le log_n_1680.1) log_n_1680.2).trans hhigh⟩

private theorem intervalNumeric_1680 :
    Real.log (↑(40:ℕ):ℝ) * Real.log (Real.log (↑(1680:ℕ):ℝ)) ≤
      (101734/100000:ℝ) * Real.log (↑(1680:ℕ):ℝ) := by
  norm_num only [Nat.cast_ofNat]
  have hd := logD40.2
  rw [div_one] at hd
  calc
    _ ≤ _ := mul_le_mul hd log_log_n_1680.2
      (Real.log_nonneg (by linarith only [log_n_1680.1])) (by norm_num)
    _ ≤ _ := by
      apply le_trans ?_ (mul_le_mul_of_nonneg_left log_n_1680.1 (by norm_num))
      norm_num

private theorem logN_scaled_2520 : (207395194346/1000000000000:ℝ) ≤ Real.log (315/256) ∧
    Real.log (315/256) ≤ (207395194347/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN_2520 : (7832014180503/1000000000000:ℝ) ≤ Real.log (2520/1) ∧
    Real.log (2520/1) ≤ (7832014180508/1000000000000:ℝ) := by
  rw [show (2520/1:ℝ) = 2^11*(315/256) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logN_scaled_2520.1,log_two_bounds.1]
  · linarith only [logN_scaled_2520.2,log_two_bounds.2]

private theorem logLower_scaled_2520 : (671925354691/1000000000000:ℝ) ≤ Real.log (7832014180503/4000000000000) ∧
    Real.log (7832014180503/4000000000000) ≤ (671925354692/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logLower_2520 : (2058219715809/1000000000000:ℝ) ≤ Real.log (7832014180503/1000000000000) ∧
    Real.log (7832014180503/1000000000000) ≤ (2058219715814/1000000000000:ℝ) := by
  rw [show (7832014180503/1000000000000:ℝ) = 2^2*(7832014180503/4000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logLower_scaled_2520.1,log_two_bounds.1]
  · linarith only [logLower_scaled_2520.2,log_two_bounds.2]

private theorem logUpper_scaled_2520 : (671925354692/1000000000000:ℝ) ≤ Real.log (1958003545127/1000000000000) ∧
    Real.log (1958003545127/1000000000000) ≤ (671925354693/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logUpper_2520 : (2058219715810/1000000000000:ℝ) ≤ Real.log (1958003545127/250000000000) ∧
    Real.log (1958003545127/250000000000) ≤ (2058219715815/1000000000000:ℝ) := by
  rw [show (1958003545127/250000000000:ℝ) = 2^2*(1958003545127/1000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logUpper_scaled_2520.1,log_two_bounds.1]
  · linarith only [logUpper_scaled_2520.2,log_two_bounds.2]

private theorem log_n_2520 : (7832014180503/1000000000000:ℝ) ≤ Real.log 2520 ∧ Real.log 2520 ≤ (7832014180508/1000000000000:ℝ) := by
  simpa only [div_one] using logN_2520

private theorem log_log_n_2520 :
    (2058219715809/1000000000000:ℝ) ≤ Real.log (Real.log 2520) ∧
      Real.log (Real.log 2520) ≤ (2058219715815/1000000000000:ℝ) := by
  have hl : (0:ℝ) < 7832014180503/1000000000000 := by norm_num
  have hlow : (2058219715809/1000000000000:ℝ) ≤ Real.log (7832014180503/1000000000000) := by
    convert logLower_2520.1 using 1 <;> norm_num
  have hhigh : Real.log (7832014180508/1000000000000) ≤ (2058219715815/1000000000000:ℝ) := by
    convert logUpper_2520.2 using 1 <;> norm_num
  exact ⟨hlow.trans (Real.log_le_log hl log_n_2520.1),
    (Real.log_le_log (hl.trans_le log_n_2520.1) log_n_2520.2).trans hhigh⟩

private theorem intervalNumeric_2520 :
    Real.log (↑(48:ℕ):ℝ) * Real.log (Real.log (↑(2520:ℕ):ℝ)) ≤
      (101734/100000:ℝ) * Real.log (↑(2520:ℕ):ℝ) := by
  norm_num only [Nat.cast_ofNat]
  have hd := logD48.2
  rw [div_one] at hd
  calc
    _ ≤ _ := mul_le_mul hd log_log_n_2520.2
      (Real.log_nonneg (by linarith only [log_n_2520.1])) (by norm_num)
    _ ≤ _ := by
      apply le_trans ?_ (mul_le_mul_of_nonneg_left log_n_2520.1 (by norm_num))
      norm_num

private theorem divisor_pos (n : ℕ) (hn : 0<n) : 0<n.divisors.card :=
  Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩

private theorem ratio_interval (n a d : ℕ) (hn : 0<n) (ha : a≤n)
    (ha' : Real.exp 1 ≤ Real.log (a:ℝ)) (hd : n.divisors.card ≤ d)
    (hcheck : Real.log (d:ℝ)*Real.log (Real.log (a:ℝ)) ≤
      (101734/100000:ℝ)*Real.log (a:ℝ)) :
    Real.log (n.divisors.card:ℝ)*Real.log (Real.log (n:ℝ)) ≤
      (101734/100000:ℝ)*Real.log (n:ℝ) := by
  have hla : 0 < Real.log (a:ℝ) := (Real.exp_pos _).trans_le ha'
  have ha0 : 0 < (a:ℝ) := by
    by_contra h
    have hz : a=0 := by exact_mod_cast (show (a:ℝ)=0 from le_antisymm (le_of_not_gt h) (by positivity))
    rw [hz,Nat.cast_zero,Real.log_zero] at hla
    exact (lt_irrefl _) hla
  have hL : Real.log (a:ℝ) ≤ Real.log (n:ℝ) := Real.log_le_log ha0 (by exact_mod_cast ha)
  have hln := hla.trans_le hL
  have hrel := Real.log_div_self_antitoneOn (show Real.log (a:ℝ) ∈ Set.Ici (Real.exp 1) from ha')
    (show Real.log (n:ℝ) ∈ Set.Ici (Real.exp 1) from ha'.trans hL) hL
  have hcnt : 0 < (n.divisors.card:ℝ) := by exact_mod_cast divisor_pos n hn
  have hd' : (n.divisors.card:ℝ) ≤ d := by exact_mod_cast hd
  have hlD : Real.log (n.divisors.card:ℝ) ≤ Real.log (d:ℝ) := Real.log_le_log hcnt hd'
  have hd0 : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1≤d by have := divisor_pos n hn; omega)
  have hln1 : 1 ≤ Real.log (n:ℝ) := (by linarith only [Real.exp_one_gt_d9] : (1:ℝ) ≤ Real.exp 1).trans (ha'.trans hL)
  apply (div_le_iff₀ hln).mp
  rw [mul_div_assoc]
  calc
    _ ≤ Real.log (d:ℝ)*(Real.log (Real.log (n:ℝ))/Real.log (n:ℝ)) :=
      mul_le_mul_of_nonneg_right hlD (div_nonneg (Real.log_nonneg hln1) hln.le)
    _ ≤ Real.log (d:ℝ)*(Real.log (Real.log (a:ℝ))/Real.log (a:ℝ)) :=
      mul_le_mul_of_nonneg_left hrel (Real.log_nonneg hd0)
    _ ≤ _ := by rw [← mul_div_assoc]; exact (div_le_iff₀ hla).mpr hcheck

private theorem small_ratio (n : ℕ) (hn : 3≤n) (hd : n.divisors.card≤6) :
    Real.log (n.divisors.card:ℝ)*Real.log (Real.log (n:ℝ)) ≤
      (101734/100000:ℝ)*Real.log (n:ℝ) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hln := Real.log_pos (show 1 < (n:ℝ) by linarith)
  have hln1 : 1 ≤ Real.log (n:ℝ) :=
    (Real.le_log_iff_exp_le (by positivity)).2 (Real.exp_one_lt_d9.le.trans (by linarith only [hn']))
  have hT := Real.log_le_sub_one_of_pos (div_pos hln (by norm_num : (0:ℝ)<2))
  rw [Real.log_div hln.ne' (by norm_num)] at hT
  have hr : Real.log (Real.log (n:ℝ)) ≤ Real.log (n:ℝ)/2 := by
    linarith only [hT,log_two_bounds.2]
  have hcnt : 0 < (n.divisors.card:ℝ) := by exact_mod_cast divisor_pos n (by omega)
  have hD : Real.log (n.divisors.card:ℝ) ≤ 2 := by
    have hd' : (n.divisors.card:ℝ) ≤ 6 := by exact_mod_cast hd
    exact (Real.log_le_log hcnt hd').trans (by
      have h := logD6.2
      rw [div_one] at h
      linarith only [h])
  calc
    _ ≤ 2*(Real.log (n:ℝ)/2) :=
      mul_le_mul hD hr (Real.log_nonneg hln1) (by norm_num)
    _ ≤ _ := by linarith only [hln]

theorem target_bound : target_pred (101734/100000) := by
  intro n hn
  obtain ⟨hn,hN⟩ := hn
  have he : ((Finset.Icc 1 n).filter (fun d => d∣n))=n.divisors := by
    ext d
    simp only [Nat.mem_divisors,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · exact fun h => ⟨h.2,by omega⟩
    · intro h
      exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega),Nat.le_of_dvd (by omega) h.1⟩,h.1⟩
  rw [he]
  have hc := hist_cap n (by omega) hN
  by_cases hs : n<16
  · apply small_ratio n hn
    have ht : histCap n≤6 := by
      unfold histCap
      by_cases h2 : n<2
      · rw [ite_eq_left h2]; omega
      rw [ite_eq_right h2]
      by_cases h4 : n<4
      · rw [ite_eq_left h4]; omega
      rw [ite_eq_right h4]
      by_cases h6 : n<6
      · rw [ite_eq_left h6]; omega
      rw [ite_eq_right h6]
      by_cases h12 : n<12
      · rw [ite_eq_left h12]; omega
      rw [ite_eq_right h12,ite_eq_left (show n<24 by omega)]
    exact hc.trans ht
  by_cases h24 : n<24
  · apply ratio_interval n 16 6 (by omega) (by omega) ?_ ?_ intervalNumeric_16
    · have h := log_n_16.1
      norm_num only [Nat.cast_ofNat]
      linarith only [h,Real.exp_one_lt_d9]
    · simpa only [histCap,(show ¬ n<2 by omega),(show ¬ n<4 by omega),(show ¬ n<6 by omega),(show ¬ n<12 by omega),h24,ite_false,ite_true] using hc
  by_cases h36 : n<36
  · apply ratio_interval n 24 8 (by omega) (by omega) ?_ ?_ intervalNumeric_24
    · have h := log_n_24.1
      norm_num only [Nat.cast_ofNat]
      linarith only [h,Real.exp_one_lt_d9]
    · simpa only [histCap,(show ¬ n<2 by omega),(show ¬ n<4 by omega),(show ¬ n<6 by omega),(show ¬ n<12 by omega),(show ¬ n<24 by omega),h36,ite_false,ite_true] using hc
  by_cases h48 : n<48
  · apply ratio_interval n 36 9 (by omega) (by omega) ?_ ?_ intervalNumeric_36
    · have h := log_n_36.1
      norm_num only [Nat.cast_ofNat]
      linarith only [h,Real.exp_one_lt_d9]
    · simpa only [histCap,(show ¬ n<2 by omega),(show ¬ n<4 by omega),(show ¬ n<6 by omega),(show ¬ n<12 by omega),(show ¬ n<24 by omega),(show ¬ n<36 by omega),h48,ite_false,ite_true] using hc
  by_cases h60 : n<60
  · apply ratio_interval n 48 10 (by omega) (by omega) ?_ ?_ intervalNumeric_48
    · have h := log_n_48.1
      norm_num only [Nat.cast_ofNat]
      linarith only [h,Real.exp_one_lt_d9]
    · simpa only [histCap,(show ¬ n<2 by omega),(show ¬ n<4 by omega),(show ¬ n<6 by omega),(show ¬ n<12 by omega),(show ¬ n<24 by omega),(show ¬ n<36 by omega),(show ¬ n<48 by omega),h60,ite_false,ite_true] using hc
  by_cases h120 : n<120
  · apply ratio_interval n 60 12 (by omega) (by omega) ?_ ?_ intervalNumeric_60
    · have h := log_n_60.1
      norm_num only [Nat.cast_ofNat]
      linarith only [h,Real.exp_one_lt_d9]
    · simpa only [histCap,(show ¬ n<2 by omega),(show ¬ n<4 by omega),(show ¬ n<6 by omega),(show ¬ n<12 by omega),(show ¬ n<24 by omega),(show ¬ n<36 by omega),(show ¬ n<48 by omega),(show ¬ n<60 by omega),h120,ite_false,ite_true] using hc
  by_cases h180 : n<180
  · apply ratio_interval n 120 16 (by omega) (by omega) ?_ ?_ intervalNumeric_120
    · have h := log_n_120.1
      norm_num only [Nat.cast_ofNat]
      linarith only [h,Real.exp_one_lt_d9]
    · simpa only [histCap,(show ¬ n<2 by omega),(show ¬ n<4 by omega),(show ¬ n<6 by omega),(show ¬ n<12 by omega),(show ¬ n<24 by omega),(show ¬ n<36 by omega),(show ¬ n<48 by omega),(show ¬ n<60 by omega),(show ¬ n<120 by omega),h180,ite_false,ite_true] using hc
  by_cases h240 : n<240
  · apply ratio_interval n 180 18 (by omega) (by omega) ?_ ?_ intervalNumeric_180
    · have h := log_n_180.1
      norm_num only [Nat.cast_ofNat]
      linarith only [h,Real.exp_one_lt_d9]
    · simpa only [histCap,(show ¬ n<2 by omega),(show ¬ n<4 by omega),(show ¬ n<6 by omega),(show ¬ n<12 by omega),(show ¬ n<24 by omega),(show ¬ n<36 by omega),(show ¬ n<48 by omega),(show ¬ n<60 by omega),(show ¬ n<120 by omega),(show ¬ n<180 by omega),h240,ite_false,ite_true] using hc
  by_cases h360 : n<360
  · apply ratio_interval n 240 20 (by omega) (by omega) ?_ ?_ intervalNumeric_240
    · have h := log_n_240.1
      norm_num only [Nat.cast_ofNat]
      linarith only [h,Real.exp_one_lt_d9]
    · simpa only [histCap,(show ¬ n<2 by omega),(show ¬ n<4 by omega),(show ¬ n<6 by omega),(show ¬ n<12 by omega),(show ¬ n<24 by omega),(show ¬ n<36 by omega),(show ¬ n<48 by omega),(show ¬ n<60 by omega),(show ¬ n<120 by omega),(show ¬ n<180 by omega),(show ¬ n<240 by omega),h360,ite_false,ite_true] using hc
  by_cases h720 : n<720
  · apply ratio_interval n 360 24 (by omega) (by omega) ?_ ?_ intervalNumeric_360
    · have h := log_n_360.1
      norm_num only [Nat.cast_ofNat]
      linarith only [h,Real.exp_one_lt_d9]
    · simpa only [histCap,(show ¬ n<2 by omega),(show ¬ n<4 by omega),(show ¬ n<6 by omega),(show ¬ n<12 by omega),(show ¬ n<24 by omega),(show ¬ n<36 by omega),(show ¬ n<48 by omega),(show ¬ n<60 by omega),(show ¬ n<120 by omega),(show ¬ n<180 by omega),(show ¬ n<240 by omega),(show ¬ n<360 by omega),h720,ite_false,ite_true] using hc
  by_cases h840 : n<840
  · apply ratio_interval n 720 30 (by omega) (by omega) ?_ ?_ intervalNumeric_720
    · have h := log_n_720.1
      norm_num only [Nat.cast_ofNat]
      linarith only [h,Real.exp_one_lt_d9]
    · simpa only [histCap,(show ¬ n<2 by omega),(show ¬ n<4 by omega),(show ¬ n<6 by omega),(show ¬ n<12 by omega),(show ¬ n<24 by omega),(show ¬ n<36 by omega),(show ¬ n<48 by omega),(show ¬ n<60 by omega),(show ¬ n<120 by omega),(show ¬ n<180 by omega),(show ¬ n<240 by omega),(show ¬ n<360 by omega),(show ¬ n<720 by omega),h840,ite_false,ite_true] using hc
  by_cases h1260 : n<1260
  · apply ratio_interval n 840 32 (by omega) (by omega) ?_ ?_ intervalNumeric_840
    · have h := log_n_840.1
      norm_num only [Nat.cast_ofNat]
      linarith only [h,Real.exp_one_lt_d9]
    · simpa only [histCap,(show ¬ n<2 by omega),(show ¬ n<4 by omega),(show ¬ n<6 by omega),(show ¬ n<12 by omega),(show ¬ n<24 by omega),(show ¬ n<36 by omega),(show ¬ n<48 by omega),(show ¬ n<60 by omega),(show ¬ n<120 by omega),(show ¬ n<180 by omega),(show ¬ n<240 by omega),(show ¬ n<360 by omega),(show ¬ n<720 by omega),(show ¬ n<840 by omega),h1260,ite_false,ite_true] using hc
  by_cases h1680 : n<1680
  · apply ratio_interval n 1260 36 (by omega) (by omega) ?_ ?_ intervalNumeric_1260
    · have h := log_n_1260.1
      norm_num only [Nat.cast_ofNat]
      linarith only [h,Real.exp_one_lt_d9]
    · simpa only [histCap,(show ¬ n<2 by omega),(show ¬ n<4 by omega),(show ¬ n<6 by omega),(show ¬ n<12 by omega),(show ¬ n<24 by omega),(show ¬ n<36 by omega),(show ¬ n<48 by omega),(show ¬ n<60 by omega),(show ¬ n<120 by omega),(show ¬ n<180 by omega),(show ¬ n<240 by omega),(show ¬ n<360 by omega),(show ¬ n<720 by omega),(show ¬ n<840 by omega),(show ¬ n<1260 by omega),h1680,ite_false,ite_true] using hc
  by_cases h2520 : n<2520
  · apply ratio_interval n 1680 40 (by omega) (by omega) ?_ ?_ intervalNumeric_1680
    · have h := log_n_1680.1
      norm_num only [Nat.cast_ofNat]
      linarith only [h,Real.exp_one_lt_d9]
    · simpa only [histCap,(show ¬ n<2 by omega),(show ¬ n<4 by omega),(show ¬ n<6 by omega),(show ¬ n<12 by omega),(show ¬ n<24 by omega),(show ¬ n<36 by omega),(show ¬ n<48 by omega),(show ¬ n<60 by omega),(show ¬ n<120 by omega),(show ¬ n<180 by omega),(show ¬ n<240 by omega),(show ¬ n<360 by omega),(show ¬ n<720 by omega),(show ¬ n<840 by omega),(show ¬ n<1260 by omega),(show ¬ n<1680 by omega),h2520,ite_false,ite_true] using hc
  apply ratio_interval n 2520 48 (by omega) (by omega) ?_ ?_ intervalNumeric_2520
  · have h := log_n_2520.1
    norm_num only [Nat.cast_ofNat]
    linarith only [h,Real.exp_one_lt_d9]
  · simpa only [histCap,(show ¬ n<2 by omega),(show ¬ n<4 by omega),(show ¬ n<6 by omega),(show ¬ n<12 by omega),(show ¬ n<24 by omega),(show ¬ n<36 by omega),(show ¬ n<48 by omega),(show ¬ n<60 by omega),(show ¬ n<120 by omega),(show ¬ n<180 by omega),(show ¬ n<240 by omega),(show ¬ n<360 by omega),(show ¬ n<720 by omega),(show ¬ n<840 by omega),(show ¬ n<1260 by omega),(show ¬ n<1680 by omega),(show ¬ n<2520 by omega),ite_false,ite_true] using hc

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
