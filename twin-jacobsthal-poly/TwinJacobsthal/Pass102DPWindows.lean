import TwinJacobsthal.Pass102DPRules
namespace TwinJacobsthal.Pass102.DPMesh

/-- Recover the exact prefix increments from an accepted row. -/
theorem prefixes_of_row {i : Nat} (hi : i<32768) (h : rowOK i=true) :
    prefixStep upperWeight upperMass upperVariation i=true ∧
    prefixStep lowerWeight lowerMass lowerVariation i=true := by
  cases hu : prefixStep upperWeight upperMass upperVariation i <;>
    cases hl : prefixStep lowerWeight lowerMass lowerVariation i <;>
    simp_all [rowOK,Id.run]

theorem lower_update_of_row {i : Nat} (hlo : 2048≤i) (hhi : i<32256)
    (h : rowOK i=true) (hf : lowerCut i ≠ 0) :
    i<lowerCut i ∧ lowerCut i≤32256 ∧
    lower i + roundedCost lowerWeight lowerMass lowerVariation i (lowerCut i) (D-lower (lowerCut i)) ≤ D := by
  obtain ⟨pu,pl⟩ := prefixes_of_row (by omega) h
  let check := decide (i<lowerCut i) && decide (lowerCut i≤32256) &&
    decide (lower i + roundedCost lowerWeight lowerMass lowerVariation i (lowerCut i) (D-lower (lowerCut i)) ≤ D)
  cases hc : check with
  | true => simpa [check,and_assoc] using hc
  | false =>
    dsimp only [check] at hc
    simp [rowOK,Id.run,show i<32768 by omega,pu,pl,show ¬i<2048 by omega,show ¬32256≤i by omega,hf,hc] at h


def windowSum (term : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => windowSum term a n + term (a+n)

/-- Each window mass equals the direct integer sum over that window. -/
theorem window_from_steps (weight mass variation : Nat → Nat) (a n : Nat)
    (h : ∀ k<n, prefixStep weight mass variation (a+k)=true) :
    mass (a+n) = mass a + windowSum (fun i => weight i*logStep i) a n := by
  induction n with
  | zero => simp [windowSum]
  | succ n ih =>
    have h1 := h n (by omega)
    have hm := (Bool.and_eq_true_iff.mp h1).1
    have step : mass (a+n+1)=mass (a+n)+weight (a+n)*logStep (a+n) := by simpa using hm
    have hist := ih (fun k hk => h k (by omega))
    rw [Nat.add_succ,step,hist]
    simp [windowSum,List.range_succ,Nat.add_assoc]

/-- The total variation on an interior window is the sum of adjacent absolute differences. -/
theorem variation_from_steps (weight mass variation : Nat → Nat) (a n : Nat)
    (hend : a+n<32768) (h : ∀ k<n, prefixStep weight mass variation (a+k)=true) :
    variation (a+n) = variation a + windowSum (fun i => distance (weight (i+1)) (weight i)) a n := by
  induction n with
  | zero => simp [windowSum]
  | succ n ih =>
    have hv := (Bool.and_eq_true_iff.mp (h n (by omega))).2
    have step : variation (a+n+1)=variation (a+n)+distance (weight (a+n+1)) (weight (a+n)) := by
      simpa [show a+n+1<32768 by omega] using hv
    have hist := ih (by omega) (fun k hk => h k (by omega))
    rw [Nat.add_succ,step,hist]
    simp [windowSum,List.range_succ,Nat.add_assoc]

end TwinJacobsthal.Pass102.DPMesh
