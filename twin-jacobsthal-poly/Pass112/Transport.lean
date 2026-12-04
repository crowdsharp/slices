import Pass112.Raw
import Pass111.TightScan
namespace Subcubic.Pass112
open Pass110 Pass111

def lift (s : Raw112.State) : Ledger := ⟨s.dlo,s.dhi,s.llo,s.lhi,s.peak,s.ok⟩

theorem lift_tick (s : Raw112.State) (n : ℕ) :
    lift (Raw112.tick s n) = tickFine (lift s) n := by
  have he : Raw112.primeFlag n = largeFlag n := rfl
  cases hf : largeFlag n <;>
    simp [tickFine,tick,Raw112.tick,lift,he,hf,deltaLo,deltaHi,precision]

theorem lift_march (a k : ℕ) (s : Raw112.State) :
    lift (Raw112.march a k s) = fineMarch a k (lift s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Raw112.march,fineMarch,lift_tick,ih]

theorem raw_advance {a k : ℕ} {s t : Raw112.State}
    (cert : Raw112.march a k s = t) (ha : 100000 ≤ a) (hb : a+k ≤ 20000000)
    (hs : FineValid a (lift s)) : FineValid (a+k) (lift t) :=
  fine_march ha hb hs ((lift_march a k s).symm.trans (congrArg lift cert))

end Subcubic.Pass112
