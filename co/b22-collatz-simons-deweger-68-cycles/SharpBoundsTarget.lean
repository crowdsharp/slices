import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxRecDepth 12000

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Simons-de Weger (2005) / Hercher (2023) non-existence of non-trivial
    Collatz `m`-cycles (periodic orbits with `m` local minima) for all `1 ≤ m ≤ M`
    (Simons & de Weger 2005: `M = 68`; Hercher 2023: `M = 91`). -/
def B22CollatzSimonsDeweger68CyclesBound (M : ℝ) : Prop :=
  let T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1
  ∀ n L : ℕ, 4 < n → 1 ≤ L → (T^[L] n) = n →
    let localMins : ℕ :=
      ((Finset.range L).filter (fun i =>
        (T^[i] n) % 2 = 1 ∧ (T^[(i + L - 1) % L] n) % 2 = 0)).card
    M < (localMins : ℝ)

end SharpBounds
namespace SharpBounds.OddCycle
private def T (n : ℕ) : ℕ := if n%2 = 0 then n/2 else 3*n+1
private def small (n : ℕ) : Bool := n == 0 || n == 1 || n == 2 || n == 4
private def dips (origin : ℕ) : ℕ → ℕ → Bool
  | 0, n => decide (n < origin)
  | fuel+1, n => if n < origin then true else dips origin fuel (T n)

private theorem dips_sound {origin fuel n : ℕ} (h : dips origin fuel n = true) :
    ∃ j, T^[j] n < origin := by
  induction fuel generalizing n with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ fuel ih =>
    rw [dips] at h
    split at h
    · exact ⟨0, by assumption⟩
    · obtain ⟨j,hj⟩ := ih h
      exact ⟨j+1, by simpa only [Function.iterate_succ_apply] using hj⟩

private theorem small_iter {n : ℕ} (h : small n = true) (j : ℕ) : small (T^[j] n) = true := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp [small] at ih
    rcases ih with ((hh|hh)|hh)|hh <;> rw [hh] <;> decide

private def seedOK (n : ℕ) : Bool :=
  if n ≤ 4 ∨ n%2 = 0 then true else dips n 224 n
private def blockOK (b : ℕ) : Bool :=
  (List.range 256).all fun r => seedOK (256*b+r)

private def blockTree : ℕ → ℕ → Prop
  | 0, b => blockOK b = true
  | d+1, b => blockTree d b ∧ blockTree d (b+2^d)

private theorem blockTree_sound {d b j : ℕ} (h : blockTree d b)
    (hl : b ≤ j) (hu : j < b+2^d) : blockOK j = true := by
  induction d generalizing b with
  | zero =>
    have : j = b := by simp at hu; omega
    simpa only [this, blockTree] using h
  | succ d ih =>
    obtain ⟨ha,hb⟩ := h
    rw [pow_succ] at hu
    by_cases hmid : j < b+2^d
    · exact ih ha hl hmid
    · exact ih hb (by omega) (by omega)

set_option maxHeartbeats 3200000 in
private theorem stage0 : blockTree 6 0 := by
  iterate 6 (all_goals apply And.intro)
  all_goals change blockOK _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem stage1 : blockTree 6 64 := by
  iterate 6 (all_goals apply And.intro)
  all_goals change blockOK _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem stage2 : blockTree 6 128 := by
  iterate 6 (all_goals apply And.intro)
  all_goals change blockOK _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem stage3 : blockTree 6 192 := by
  iterate 6 (all_goals apply And.intro)
  all_goals change blockOK _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem stage4 : blockTree 6 256 := by
  iterate 6 (all_goals apply And.intro)
  all_goals change blockOK _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem stage5 : blockTree 6 320 := by
  iterate 6 (all_goals apply And.intro)
  all_goals change blockOK _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem stage6 : blockTree 6 384 := by
  iterate 6 (all_goals apply And.intro)
  all_goals change blockOK _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem stage7 : blockTree 6 448 := by
  iterate 6 (all_goals apply And.intro)
  all_goals change blockOK _ = true
  all_goals decide +kernel

private theorem finite_certificate : ∀ i : Fin 8, blockTree 6 (i.val * 64) := by
  intro i
  fin_cases i
  · exact stage0
  · exact stage1
  · exact stage2
  · exact stage3
  · exact stage4
  · exact stage5
  · exact stage6
  · exact stage7


private theorem seed_certified 
    {n : ℕ} (hn : n < 131072) : seedOK n = true := by
  let b := n/256
  let i : Fin 8 := ⟨b/64, by dsimp [b]; omega⟩
  have hl : i.val*64 ≤ b := by dsimp [i]; omega
  have hu : b < i.val*64+2^6 := by dsimp [i]; omega
  have h := blockTree_sound (finite_certificate i) hl hu
  change (List.range 256).all _ = true at h
  have hs := List.all_eq_true.mp h (n%256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change seedOK (256*(n/256)+n%256) = true at hs
  simpa only [Nat.div_add_mod] using hs

private theorem reachesSmall 
    {n : ℕ} (hn : n < 131072) : ∃ j, small (T^[j] n) = true := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h4 : n ≤ 4
    · interval_cases n <;> exact ⟨5, by decide⟩
    have hdown : ∃ j, T^[j] n < n := by
      by_cases hev : n%2 = 0
      · refine ⟨1, ?_⟩
        rw [Function.iterate_one, T, if_pos hev]
        omega
      · have hc := seed_certified hn
        have hskip : ¬ (n ≤ 4 ∨ n%2 = 0) := fun h => h.elim h4 hev
        exact dips_sound (by simpa only [seedOK, if_neg hskip] using hc)
    obtain ⟨i,hi⟩ := hdown
    obtain ⟨j,hj⟩ := ih _ hi (hi.trans hn)
    exact ⟨j+i, by rwa [Function.iterate_add_apply]⟩

private theorem all_big 
    {n L : ℕ} (hn : 4<n) (hL : 0<L) (hp : Function.IsPeriodicPt T L n) (i : ℕ) :
    131072 ≤ T^[i] n := by
  by_contra! h
  obtain ⟨j,hj⟩ := reachesSmall h
  have hj' : small (T^[j+i] n) = true := by rwa [Function.iterate_add_apply]
  have hbnd : j+i ≤ L*(j+i) := by
    simpa using Nat.mul_le_mul_right (j+i) (show 1≤L by omega)
  have hh := small_iter hj' (L*(j+i)-(j+i))
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hbnd, (hp.mul_const _).eq] at hh
  simp [small] at hh
  omega

private def odds (i n : ℕ) := ((Finset.range i).filter (fun j => (T^[j] n)%2=1)).card
private theorem odds_le (i n : ℕ) : odds i n ≤ i := (Finset.card_filter_le ..).trans_eq (Finset.card_range i)
private theorem sandwich (n : ℕ) (big : ∀ i, 131072 ≤ T^[i] n) (i : ℕ) :
    let o := odds i n
    let e := i-o
    3^o*n+o ≤ 2^e*T^[i] n ∧ 131072^o*2^e*T^[i] n ≤ 393217^o*n := by
  induction i with
  | zero => simp [odds]
  | succ i ih =>
    let v := T^[i] n
    let o := odds i n
    let e := i-o
    have ho := odds_le i n
    have hlow : 3^o*n+o ≤ 2^e*v := ih.1
    have hhi : 131072^o*2^e*v ≤ 393217^o*n := ih.2
    have hn := big i
    change 131072 ≤ v at hn
    simp only [Function.iterate_succ_apply' T i n]
    change 3^(odds (i+1) n)*n + odds (i+1) n ≤ 2^(i+1-odds (i+1) n)*T v ∧
      131072^(odds (i+1) n)*2^(i+1-odds (i+1) n)*T v ≤ 393217^(odds (i+1) n)*n
    by_cases hev : v%2=0
    · have hno : (T^[i] n)%2≠1 := by change v%2≠1; omega
      have hcnt : odds (i+1) n = o := by simp [odds,o,Finset.range_add_one,Finset.filter_insert,hno]
      have hstep : 2*T v = v := by simp [T,hev]; omega
      rw [hcnt,show i+1-o = e+1 by dsimp [e,o]; omega,pow_succ]
      constructor
      · simpa only [mul_assoc,hstep] using hlow
      · calc
          _ = 131072^o*2^e*(2*T v) := by ring
          _ ≤ _ := by rwa [hstep]
    · have hodd : (T^[i] n)%2=1 := by change v%2=1; omega
      have hcnt : odds (i+1) n = o+1 := by simp [odds,o,Finset.range_add_one,Finset.filter_insert,hodd]
      rw [hcnt,Nat.add_sub_add_right,show T v=3*v+1 by simp [T,hev]]
      change 3^(o+1)*n+(o+1) ≤ 2^e*(3*v+1) ∧ 131072^(o+1)*2^e*(3*v+1) ≤ 393217^(o+1)*n
      constructor
      · rw [pow_succ]
        have he : 0 < 2^e := by positivity
        nlinarith only [hlow,he]
      · have hs : 131072*(3*v+1) ≤ 393217*v := by omega
        calc
          _ = 131072^o*2^e*(131072*(3*v+1)) := by ring
          _ ≤ 131072^o*2^e*(393217*v) := Nat.mul_le_mul_left _ hs
          _ = 393217*(131072^o*2^e*v) := by ring
          _ ≤ _ := by simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left 393217 hhi

private theorem ratio_gap {o e : ℕ} (ho : 0 < o)
    (hlo : 3^o < 2^e) (hhi : 131072^o*2^e ≤ 393217^o) : 970 < o := by
  have hL : (2 : ℕ)^1054 < 3^665 := by decide +kernel
  have hU : (393217 : ℕ)^306 < 131072^306*2^485 := by decide +kernel
  have low : (2:ℕ)^(1054*o) < 2^(665*e) := calc
    _ = (2^1054)^o := pow_mul ..
    _ < (3^665)^o := Nat.pow_lt_pow_left hL ho.ne'
    _ = (3^o)^665 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 665 o]
    _ < (2^e)^665 := Nat.pow_lt_pow_left hlo (by decide)
    _ = _ := by rw [← pow_mul, Nat.mul_comm]
  have high : 131072^(306*o)*2^(306*e) < 131072^(306*o)*2^(485*o) := calc
    _ = (131072^o*2^e)^306 := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 306 o, Nat.mul_comm 306 e]
    _ ≤ (393217^o)^306 := Nat.pow_le_pow_left hhi 306
    _ = (393217^306)^o := by rw [← pow_mul, ← pow_mul, Nat.mul_comm o 306]
    _ < (131072^306*2^485)^o := Nat.pow_lt_pow_left hU ho.ne'
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have ha := (Nat.pow_lt_pow_iff_right (by decide : (1:ℕ)<2)).1 low
  have hb := (Nat.pow_lt_pow_iff_right (by decide : (1:ℕ)<2)).1
    (lt_of_mul_lt_mul_left high (Nat.zero_le _))
  omega

private theorem odd_lower {n L : ℕ} (hn : 4<n) (hL : 0<L) (hp : Function.IsPeriodicPt T L n) :
    970 < odds L n := by
  obtain ⟨ha,hb⟩ := sandwich n (all_big hn hL hp) L
  rw [hp.eq] at ha hb
  let o := odds L n
  let e := L-o
  change 3^o*n+o ≤ 2^e*n at ha
  change 131072^o*2^e*n ≤ 393217^o*n at hb
  have hpos : o ≠ 0 := by
    intro hz
    have he : e = L := by dsimp [e]; omega
    rw [hz,he] at hb
    simp only [pow_zero,one_mul] at hb
    have htwo : 2 ≤ 2^L := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hL : 2^1 ≤ 2^L)
    nlinarith
  have hlo : 3^o < 2^e := by
    by_contra! hh
    have := Nat.mul_le_mul_right n hh
    omega
  have hhi : 131072^o*2^e ≤ 393217^o := Nat.le_of_mul_le_mul_right hb (by omega)
  exact ratio_gap (Nat.pos_of_ne_zero hpos) hlo hhi

private theorem preceding {n L : ℕ} (hp : Function.IsPeriodicPt T L n) (hL : 0<L)
    (i : ℕ) (hi : i<L) : T (T^[(i+L-1)%L] n) = T^[i] n := by
  rw [hp.iterate_mod_apply,← Function.iterate_succ_apply' T (i+L-1) n,show (i+L-1).succ = i+L by omega,Function.iterate_add_apply,hp.eq]

end SharpBounds.OddCycle
namespace SharpBounds.OddCycle
theorem checked_period_bound : SharpBounds.B22CollatzSimonsDeweger68CyclesBound 970 := by
  dsimp only [B22CollatzSimonsDeweger68CyclesBound]
  intro n L hn hL h
  change Function.IsPeriodicPt T L n at h
  have heq : ((Finset.range L).filter (fun i => (T^[i] n)%2=1 ∧ (T^[(i+L-1)%L] n)%2=0)) =
      (Finset.range L).filter (fun i => (T^[i] n)%2=1) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · intro hh
      exact ⟨hh.1,hh.2.1⟩
    · rintro ⟨hi,hh⟩
      refine ⟨hi,hh,?_⟩
      have hx := preceding h hL i hi
      by_contra hprev
      rw [T,if_neg hprev] at hx
      omega
  change (970:ℝ) < (((Finset.range L).filter (fun i => (T^[i] n)%2=1 ∧ (T^[(i+L-1)%L] n)%2=0)).card:ℝ)
  rw [heq]
  exact_mod_cast odd_lower hn hL h
end SharpBounds.OddCycle
namespace SharpBounds

theorem target_bound : B22CollatzSimonsDeweger68CyclesBound (970 : ℝ) :=
  OddCycle.checked_period_bound

end SharpBounds

#print axioms SharpBounds.target_bound
