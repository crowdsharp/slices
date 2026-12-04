import Pass110.IntegerStep
import Pass110.LargePrime

namespace Subcubic.Pass110
open Oppermann

structure Ledger where
  dlo : ℕ
  dhi : ℕ
  llo : ℕ
  lhi : ℕ
  peak : ℕ
  ok : Bool
deriving DecidableEq, Repr

def tick (s : Ledger) (n : ℕ) : Ledger :=
  let lo := s.llo + deltaLo n
  let hi := s.lhi + deltaHi n
  if largeFlag n then
    let dl := s.dlo*(n-1)/n
    let mx := max s.peak (s.dhi*s.lhi)
    ⟨dl,s.dhi*(n-1)/n+1,lo,hi,mx,s.ok && decide (100000*mx ≤ 100113*(dl*s.llo))⟩
  else ⟨s.dlo,s.dhi,lo,hi,s.peak,s.ok⟩

def march (a : ℕ) : ℕ → Ledger → Ledger
  | 0,s => s
  | k+1,s => tick (march a k s) (a+k)

def jumpAt (q : ℕ) : Prop := ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ q →
  sieveDensity p*Real.log p ≤ (1+113/100000)*(sieveDensity ((q+1:ℕ):ℝ)*Real.log q)

structure LedgerValid (n : ℕ) (s : Ledger) : Prop where
  dlo : val s.dlo ≤ sieveDensity n
  dhi : sieveDensity n ≤ val s.dhi
  llo : val s.llo ≤ Real.log n
  lhi : Real.log n ≤ val s.lhi
  prefixBound : ∀ p : ℕ, p.Prime → 3 ≤ p → p < n → sieveDensity p*Real.log p ≤ productVal s.peak
  jumps : s.ok = true → ∀ q : ℕ, q.Prime → 7080 ≤ q → q < n → jumpAt q

private theorem add_val (a b : ℕ) : val (a+b) = val a+val b := by
  unfold val; push_cast; ring

theorem ledger_next {n : ℕ} {s : Ledger} (hn : 7080 ≤ n) (hmax : n ≤ 20000000) (hs : LedgerValid n s) :
    LedgerValid (n+1) (tick s n) := by
  have h2 : 2 ≤ n := by omega
  obtain ⟨hl,hu⟩ := delta_encloses n h2
  have hl' : val (s.llo+deltaLo n) ≤ Real.log ((n+1:ℕ):ℝ) := by
    rw [add_val,Nat.cast_add,Nat.cast_one]; linarith only [hl,hs.llo]
  have hu' : Real.log ((n+1:ℕ):ℝ) ≤ val (s.lhi+deltaHi n) := by
    rw [add_val,Nat.cast_add,Nat.cast_one]; linarith only [hu,hs.lhi]
  by_cases hp : n.Prime
  · rw [tick,if_pos ((largeFlag_spec hn hmax).mpr hp)]
    have hr : 0 ≤ 1-1/(n:ℝ) := sub_nonneg.mpr ((div_le_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt.le))
    have hD := density_step n
    rw [if_pos hp] at hD
    have dl := ((density_round n s.dlo h2).1.trans (mul_le_mul_of_nonneg_left hs.dlo hr)).trans_eq hD.symm
    have dh := (hD.le.trans (mul_le_mul_of_nonneg_left hs.dhi hr)).trans (density_round n s.dhi h2).2
    have hist {p : ℕ} (hpp : p.Prime) (hp3 : 3 ≤ p) (hpn : p ≤ n) :
        sieveDensity p*Real.log p ≤ productVal (max s.peak (s.dhi*s.lhi)) := by
      rcases hpn.lt_or_eq with h|rfl
      · exact (hs.prefixBound p hpp hp3 h).trans (productVal_mono (le_max_left _ _))
      apply le_trans _ (productVal_mono (le_max_right _ _))
      rw [val_mul]
      exact mul_le_mul hs.dhi hs.lhi (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)) (by unfold val; positivity)
    refine ⟨dl,dh,hl',hu',fun p h h3 hpn => hist h h3 (by omega),?_⟩
    intro ht q hq hqz hqn
    obtain ⟨hprev,hcheck⟩ := Bool.and_eq_true_iff.mp ht
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hqn) with h|rfl
    · exact hs.jumps hprev q hq hqz h
    intro p hpp hp3 hpq
    apply (hist hpp hp3 hpq).trans
    have hnumer := productVal_mono (of_decide_eq_true hcheck)
    rw [show productVal (100000*max s.peak (s.dhi*s.lhi)) = 100000*productVal (max s.peak (s.dhi*s.lhi))
          by unfold productVal; push_cast; ring,
        show productVal (100113*(s.dlo*(q-1)/q*s.llo)) = 100113*(val (s.dlo*(q-1)/q)*val s.llo)
          by rw [← val_mul]; unfold productVal; push_cast; ring] at hnumer
    have hprod := mul_le_mul dl hs.llo (by unfold val; positivity) (sieveDensity_pos _).le
    linarith only [hnumer,hprod]
  · have hf : largeFlag n = false := Bool.eq_false_iff.mpr (fun h => hp ((largeFlag_spec hn hmax).mp h))
    simp only [tick,hf,Bool.false_eq_true,if_false]
    have he := density_step n
    rw [if_neg hp] at he
    refine ⟨hs.dlo.trans_eq he.symm,he.le.trans hs.dhi,hl',hu',?_,?_⟩
    · intro p h h3 hpn
      have hne : p ≠ n := by rintro rfl; exact hp h
      exact hs.prefixBound p h h3 (by omega)
    · intro ht q hq hqz hqn
      have hne : q ≠ n := by rintro rfl; exact hp hq
      exact hs.jumps ht q hq hqz (by omega)

theorem ledger_march {a k : ℕ} {s t : Ledger} (ha : 7080 ≤ a) (hb : a+k ≤ 20000000)
    (hs : LedgerValid a s) (ht : march a k s = t) : LedgerValid (a+k) t := by
  subst t
  induction k with
  | zero => exact hs
  | succ k ih => exact ledger_next (n:=a+k) (by omega) (by omega) (ih (by omega))

end Subcubic.Pass110
