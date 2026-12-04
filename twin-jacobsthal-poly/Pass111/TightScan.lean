import Pass110.JumpScan
namespace Subcubic.Pass111
open Pass110 Oppermann

def tickFine (s : Ledger) (n : ℕ) : Ledger :=
  let t := tick s n
  {t with ok := t.ok && decide (largeFlag n = false ∨ 25000*t.peak ≤ 25007*(t.dlo*s.llo))}

def fineMarch (a : ℕ) : ℕ → Ledger → Ledger
  | 0,s => s
  | k+1,s => tickFine (fineMarch a k s) (a+k)

def fineJump (q : ℕ) := ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ q →
  sieveDensity p*Real.log p ≤ (1+7/25000)*(sieveDensity ((q+1:ℕ):ℝ)*Real.log q)

structure FineValid (n : ℕ) (s : Ledger) : Prop where
  coarse : LedgerValid n s
  jumps : s.ok = true → ∀ q : ℕ, q.Prime → 100000 ≤ q → q < n → fineJump q

theorem fine_next {n : ℕ} {s : Ledger} (hn : 100000 ≤ n) (hb : n ≤ 20000000) (h : FineValid n s) :
    FineValid (n+1) (tickFine s n) := by
  have ht := ledger_next (by omega : 7080 ≤ n) hb h.coarse
  have prior : (tick s n).ok = true → s.ok = true := by
    intro hv
    unfold tick at hv
    split at hv
    · exact (Bool.and_eq_true_iff.mp hv).1
    · exact hv
  constructor
  · exact ⟨ht.dlo,ht.dhi,ht.llo,ht.lhi,ht.prefixBound,fun v => ht.jumps (Bool.and_eq_true_iff.mp v).1⟩
  · intro v q hq hqz hqn
    obtain ⟨hprev,hcheck⟩ := Bool.and_eq_true_iff.mp v
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hqn) with hlt|rfl
    · exact h.jumps (prior hprev) q hq hqz hlt
    intro p hp h3 hpq
    let t := tick s q
    have hflag := (largeFlag_spec (by omega) hb).mpr hq
    have hc : 25000*t.peak ≤ 25007*(t.dlo*s.llo) := by
      have hh := of_decide_eq_true hcheck
      simpa [hflag,t] using hh
    have hm := ht.prefixBound p hp h3 (Nat.lt_succ_of_le hpq)
    apply hm.trans
    have hnum := productVal_mono hc
    rw [show productVal (25000*t.peak) = 25000*productVal t.peak by unfold productVal; push_cast; ring,
        show productVal (25007*(t.dlo*s.llo)) = 25007*(val t.dlo*val s.llo)
          by rw [← val_mul]; unfold productVal; push_cast; ring] at hnum
    have hprod := mul_le_mul ht.dlo h.coarse.llo (by unfold val; positivity) (sieveDensity_pos _).le
    change productVal t.peak ≤ _
    change val t.dlo * _ ≤ _ at hprod
    linarith only [hnum,hprod]

theorem fine_march {a k : ℕ} {s t : Ledger} (ha : 100000 ≤ a) (hb : a+k ≤ 20000000)
    (hs : FineValid a s) (ht : fineMarch a k s = t) : FineValid (a+k) t := by
  subst t
  induction k with
  | zero => exact hs
  | succ k ih => exact fine_next (n:=a+k) (by omega) (by omega) (ih (by omega))

end Subcubic.Pass111
