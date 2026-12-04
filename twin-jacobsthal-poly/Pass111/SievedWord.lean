import Pass111.StrikeMask

namespace Subcubic.Pass111
open Pass110

/-- Union of composite positions contributed by the listed trial divisors. -/
def compositeWord (a w : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => strikeMask a w p ||| compositeWord a w ps

private theorem composite_bits {a w i : ℕ} (hi : i < w) (ps : List ℕ)
    (hpos : ∀ p ∈ ps, 0 < p) :
    (compositeWord a w ps).testBit i = true ↔ ∃ p ∈ ps, p ∣ a+i := by
  induction ps with
  | nil => simp [compositeWord]
  | cons p ps ih =>
    rw [compositeWord,Nat.testBit_or,Bool.or_eq_true,strike_bits (hpos _ (by simp)) hi,
      ih (fun q hq => hpos q (by simp [hq]))]
    simp

def trialPrimes : List ℕ := (List.range 4474).filter Pass108.checkPrime

private theorem trial_mem {p : ℕ} : p ∈ trialPrimes ↔ p < 4474 ∧ p.Prime := by
  simp only [trialPrimes,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨h,hp⟩; exact ⟨h,Pass108.checkPrime_sound hp⟩
  · rintro ⟨h,hp⟩; exact ⟨h,(checkPrime_complete (by omega)).mpr hp⟩

theorem certified_word {a w i : ℕ} (ha : 7080 ≤ a) (hw : a+w ≤ 20000000) (hi : i < w) :
    (compositeWord a w trialPrimes).testBit i = false ↔ (a+i).Prime := by
  rw [Bool.eq_false_iff, ne_eq,composite_bits (a:=a) hi trialPrimes (fun _ h => (trial_mem.mp h).2.pos)]
  constructor
  · intro h
    by_contra hnot
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < a+i) hnot
    have hb : (a+i).minFac < 4474 := by nlinarith
    exact h ⟨_,trial_mem.mpr ⟨hb,Nat.minFac_prime (by omega)⟩,Nat.minFac_dvd _⟩
  · rintro hp ⟨p,hp',hd⟩
    obtain ⟨hb,hq⟩ := trial_mem.mp hp'
    rcases hp.eq_one_or_self_of_dvd p hd with h|h
    · exact hq.ne_one h
    · omega

end Subcubic.Pass111
