import Pass69Trial
import Pass78Count
import Pass70Strict

namespace TwinBrunSieve.Certificate79
open Certificate69

/-- A non-coprime modulus needs no factor witness since its weight vanishes. -/
def valid (q : ℕ) (fs : List ℕ) : Bool :=
  !decide (q.Coprime 6) || (decide (fs.prod=q) && fs.all (fun p =>
    decide (p≤180002) && Certificate78.testPrime p))

def witnessWeight (q : ℕ) (fs : List ℕ) : ℚ :=
  if q.Coprime 6 then
    if fs.Nodup then ∏ p ∈ fs.toFinset, (2/((p:ℚ)-2)) else 0
  else 0

theorem witnessWeight_eq {q : ℕ} (hq : q ≠ 0) {fs : List ℕ} (hv : valid q fs=true) :
    witnessWeight q fs = fiveRoughSieve q := by
  by_cases hc : q.Coprime 6
  · simp [valid,hc,List.all_eq_true] at hv
    have h := Certificate52.fiveRoughSieve_of_factor_list hq hv.1
      (fun p hp => (Certificate78.testPrime_iff (hv.2 p hp).1).mp (hv.2 p hp).2)
    unfold witnessWeight
    rw [if_pos hc,h]
    by_cases hd : fs.Nodup
    · rw [if_pos hd,if_pos ⟨hd,hc⟩]
    · rw [if_neg hd,if_neg (fun hh => hd hh.1)]
  · simp [witnessWeight,hc,Certificate52.fiveRoughSieve_of_not_coprime hc]

end TwinBrunSieve.Certificate79
