import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic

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
private def hits : ℕ → ℕ → Bool
  | 0,n => small n
  | t+1,n => small n || hits t (T n)
private theorem hits_sound {n t : ℕ} (h : hits t n = true) : ∃ j, small (T^[j] n) = true := by
  induction t generalizing n with
  | zero => exact ⟨0,h⟩
  | succ t ih =>
    rw [hits,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨0,h⟩
    · obtain ⟨j,hj⟩ := ih h
      exact ⟨j+1,hj⟩
private theorem small_iter {n : ℕ} (h : small n = true) (j : ℕ) : small (T^[j] n) = true := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp [small] at ih
    rcases ih with ((hh|hh)|hh)|hh <;> rw [hh] <;> decide

private def blockOK (b : ℕ) : Bool := (List.range 64).all fun r => hits 240 (64*b+r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem blocks_ok (b : Fin 64) : blockOK b = true := by
  fin_cases b <;> decide +kernel
private theorem all_big {n L : ℕ} (hn : 4<n) (hL : 0<L) (hp : Function.IsPeriodicPt T L n) (i : ℕ) :
    4096 ≤ T^[i] n := by
  by_contra! h
  let v := T^[i] n
  have hv : v < 4096 := h
  have hb := blocks_ok ⟨v/64,by omega⟩
  change (List.range 64).all _ = true at hb
  have hhit := List.all_eq_true.mp hb (v%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change hits 240 (64*(v/64)+v%64) = true at hhit
  rw [Nat.div_add_mod] at hhit
  obtain ⟨j,hj⟩ := hits_sound hhit
  have hj' : small (T^[j+i] n) = true := by rwa [Function.iterate_add_apply]
  have hbnd : j+i ≤ L*(j+i) := by simpa using Nat.mul_le_mul_right (j+i) (show 1≤L by omega)
  have hh := small_iter hj' (L*(j+i)-(j+i))
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel hbnd,(hp.mul_const _).eq] at hh
  simp [small] at hh
  omega

private def odds (i n : ℕ) := ((Finset.range i).filter (fun j => (T^[j] n)%2=1)).card
private theorem odds_le (i n : ℕ) : odds i n ≤ i := (Finset.card_filter_le ..).trans_eq (Finset.card_range i)
private theorem sandwich (n : ℕ) (big : ∀ i, 4096 ≤ T^[i] n) (i : ℕ) :
    let o := odds i n
    let e := i-o
    3^o*n+o ≤ 2^e*T^[i] n ∧ 4096^o*2^e*T^[i] n ≤ 12289^o*n := by
  induction i with
  | zero => simp [odds]
  | succ i ih =>
    let v := T^[i] n
    let o := odds i n
    let e := i-o
    have ho := odds_le i n
    have hlow : 3^o*n+o ≤ 2^e*v := ih.1
    have hhi : 4096^o*2^e*v ≤ 12289^o*n := ih.2
    have hn := big i
    change 4096 ≤ v at hn
    simp only [Function.iterate_succ_apply' T i n]
    change 3^(odds (i+1) n)*n + odds (i+1) n ≤ 2^(i+1-odds (i+1) n)*T v ∧
      4096^(odds (i+1) n)*2^(i+1-odds (i+1) n)*T v ≤ 12289^(odds (i+1) n)*n
    by_cases hev : v%2=0
    · have hno : (T^[i] n)%2≠1 := by change v%2≠1; omega
      have hcnt : odds (i+1) n = o := by simp [odds,o,Finset.range_add_one,Finset.filter_insert,hno]
      have hstep : 2*T v = v := by simp [T,hev]; omega
      rw [hcnt,show i+1-o = e+1 by dsimp [e,o]; omega,pow_succ]
      constructor
      · simpa only [mul_assoc,hstep] using hlow
      · calc
          _ = 4096^o*2^e*(2*T v) := by ring
          _ ≤ _ := by rwa [hstep]
    · have hodd : (T^[i] n)%2=1 := by change v%2=1; omega
      have hcnt : odds (i+1) n = o+1 := by simp [odds,o,Finset.range_add_one,Finset.filter_insert,hodd]
      rw [hcnt,Nat.add_sub_add_right,show T v=3*v+1 by simp [T,hev]]
      change 3^(o+1)*n+(o+1) ≤ 2^e*(3*v+1) ∧ 4096^(o+1)*2^e*(3*v+1) ≤ 12289^(o+1)*n
      constructor
      · rw [pow_succ]
        have he : 0 < 2^e := by positivity
        nlinarith only [hlow,he]
      · have hs : 4096*(3*v+1) ≤ 12289*v := by omega
        calc
          _ = 4096^o*2^e*(4096*(3*v+1)) := by ring
          _ ≤ 4096^o*2^e*(12289*v) := Nat.mul_le_mul_left _ hs
          _ = 12289*(4096^o*2^e*v) := by ring
          _ ≤ _ := by simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left 12289 hhi

private theorem exponent_gap (o : Fin 147) (ho : 0 < o.val) :
    12289^o.val < 4096^o.val*2^(Nat.log 2 (3^o.val)+1) := by
  fin_cases o <;> first | exact False.elim ((Nat.lt_irrefl 0) ho) | decide +kernel

private theorem odd_lower {n L : ℕ} (hn : 4<n) (hL : 0<L) (hp : Function.IsPeriodicPt T L n) :
    146 < odds L n := by
  obtain ⟨ha,hb⟩ := sandwich n (all_big hn hL hp) L
  rw [hp.eq] at ha hb
  let o := odds L n
  let e := L-o
  change 3^o*n+o ≤ 2^e*n at ha
  change 4096^o*2^e*n ≤ 12289^o*n at hb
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
  have hhi : 4096^o*2^e ≤ 12289^o := Nat.le_of_mul_le_mul_right hb (by omega)
  by_contra! h
  have hgap := exponent_gap ⟨o,by change o ≤ 146 at h; omega⟩ (show 0<o from Nat.pos_of_ne_zero hpos)
  have hel : Nat.log 2 (3^o) < e := (Nat.log_lt_of_lt_pow (by positivity) hlo)
  have hpow := Nat.pow_le_pow_right (by decide : 0<2) (show Nat.log 2 (3^o)+1 ≤ e by omega)
  exact (not_lt_of_ge hhi) (lt_of_lt_of_le hgap (Nat.mul_le_mul_left _ hpow))

private theorem preceding {n L : ℕ} (hp : Function.IsPeriodicPt T L n) (hL : 0<L)
    (i : ℕ) (hi : i<L) : T (T^[(i+L-1)%L] n) = T^[i] n := by
  rw [hp.iterate_mod_apply,← Function.iterate_succ_apply' T (i+L-1) n,show (i+L-1).succ = i+L by omega,Function.iterate_add_apply,hp.eq]

end SharpBounds.OddCycle
namespace SharpBounds.OddCycle
theorem _root_.SharpBounds.target_bound : SharpBounds.B22CollatzSimonsDeweger68CyclesBound 146 := by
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
  change (146:ℝ) < (((Finset.range L).filter (fun i => (T^[i] n)%2=1 ∧ (T^[(i+L-1)%L] n)%2=0)).card:ℝ)
  rw [heq]
  exact_mod_cast odd_lower hn hL h
end SharpBounds.OddCycle
#print axioms SharpBounds.target_bound
