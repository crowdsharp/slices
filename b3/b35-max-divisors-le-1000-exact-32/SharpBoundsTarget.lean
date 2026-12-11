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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b35-max-divisors-le-1000-exact-32/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Maximum Divisor Count max_{1≤n≤1000} d(n) = C (Attained Uniquely at Highly Composite n = 840) (`max_{1 <= n <= 1000} d(n) = C = 32`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ n ∈ Finset.Icc 1 1000, (n.divisors.card : ℝ) ≤ C) ∧ ∃ n ∈ Finset.Icc 1 1000, C ≤ (n.divisors.card : ℝ)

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
private def histCap (n : ℕ) : ℕ := if n<2 then 1 else if n<4 then 2 else if n<6 then 3 else if n<12 then 4 else if n<24 then 6 else if n<36 then 8 else if n<48 then 9 else if n<60 then 10 else if n<120 then 12 else if n<180 then 16 else if n<240 then 18 else if n<360 then 20 else if n<720 then 24 else if n<840 then 30 else 32
private def capGood (n : ℕ) : Bool := decide (1000<n) || Nat.ble (divisorsFast n) (histCap n)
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
private theorem cap_chunks (i : Fin 16) : scan capGood (i.val*64) 64=true := by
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

private theorem hist_cap (n : ℕ) (hn : 0<n) (hN : n≤1000) :
    n.divisors.card ≤ histCap n := by
  let b : Fin 16 := ⟨n/64,by omega⟩
  have hb := scan_sound capGood (b.val*64) 64 (cap_chunks b) (n%64) (by omega)
  have he : b.val*64+n%64=n := by dsimp [b]; omega
  rw [he] at hb
  simp only [capGood,decide_eq_false (not_lt_of_ge hN),Bool.false_or,Nat.ble_eq,
    divisorsFast_spec n hn (by omega : n≤7560)] at hb
  exact hb

theorem target_bound : target_pred (32) := by
  constructor
  · intro n hn
    obtain ⟨h1,hN⟩ := Finset.mem_Icc.mp hn
    have h := hist_cap n (by omega) hN
    have h' : histCap n ≤ 32 := by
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
      all_goals omega
    exact_mod_cast h.trans h'
  · refine ⟨840,Finset.mem_Icc.mpr ⟨by decide,by decide⟩,?_⟩
    have h := divisorsFast_spec 840 (by decide) (by decide)
    rw [show divisorsFast 840 = 32 by rfl] at h
    rw [← h]
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
