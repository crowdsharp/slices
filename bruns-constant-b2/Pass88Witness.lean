import Pass88Mass
import Pass83TallySound

namespace TwinBrunSieve.Certificate88
open Certificate69

def validFactors (q : ℕ) (fs : List ℕ) : Bool :=
  !decide (q.Coprime 6) || (decide (fs.prod=q) && fs.all (fun p =>
    decide (p≤9699692) && Certificate83.primeFlag p))

theorem witnessWeight_eq {q : ℕ} (hq : q ≠ 0) {fs : List ℕ} (h : validFactors q fs=true) :
    Certificate79.witnessWeight q fs = rationalWeight q := by
  rw [rationalWeight_eq hq]
  by_cases hc : q.Coprime 6
  · simp [validFactors,hc,List.all_eq_true] at h
    have he := Certificate52.fiveRoughSieve_of_factor_list hq h.1
      (fun p hp => (Certificate83.primeFlag_iff (h.2 p hp).1).mp (h.2 p hp).2)
    unfold Certificate79.witnessWeight
    rw [if_pos hc,he]
    by_cases hd : fs.Nodup
    · rw [if_pos hd,if_pos ⟨hd,hc⟩]
    · rw [if_neg hd,if_neg (fun hh => hd hh.1)]
  · simp [Certificate79.witnessWeight,hc,Certificate52.fiveRoughSieve_of_not_coprime hc]

def weightTally (q acc : ℕ) : List (List ℕ) → Option ℕ
  | [] => some acc
  | fs::rest =>
    if validFactors q fs then
      weightTally (q+1) (acc+⌊(massScale:ℚ)*Certificate79.witnessWeight q fs⌋₊) rest
    else none

theorem weightTally_sound (rows : List (List ℕ)) (q acc total : ℕ) (hq : 0<q)
    (h : weightTally q acc rows = some total) :
    acc + blockSum massUnits q rows.length = total := by
  induction rows generalizing q acc with
  | nil => simpa [weightTally,blockSum] using h
  | cons fs rest ih =>
    by_cases hv : validFactors q fs = true
    · simp only [weightTally,hv,if_true] at h
      have ht := ih (q+1) _ (by omega) h
      rw [witnessWeight_eq (by omega) hv] at ht
      rw [List.length_cons,Nat.add_comm rest.length 1,blockSum_add]
      simpa only [massUnits,blockSum,Nat.add_zero,Nat.zero_add,Nat.add_assoc] using ht
    · simp [weightTally,hv] at h
end TwinBrunSieve.Certificate88
