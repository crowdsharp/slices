import Pass90H6Factor
import Pass83TallySound

namespace TwinBrunSieve.Certificate90H6

private theorem partial_range (n : ℕ) :
    h6PartialProduct n = ∏ p ∈ Finset.range (n+1), if p.Prime then 1+h6LocalExcess p else 1 := by
  unfold h6PartialProduct primeCutoff
  calc
    _ = ∏ p ∈ (Finset.range (n+1)).filter Nat.Prime, (1+h6LocalExcess p) :=
      Finset.prod_subtype_eq_prod_filter (s:=Finset.range (n+1)) (p:=Nat.Prime)
        (fun p : ℕ => 1+h6LocalExcess p)
    _ = _ := by rw [Finset.prod_filter]

private theorem partial_step (a : ℕ) : h6PartialProduct (a+1)=h6PartialProduct a *
    (if (a+1).Prime then (1+h6LocalExcess (a+1)) else 1) := by
  rw [partial_range,partial_range,Finset.prod_range_succ]

def Encloses (a l u : ℕ) : Prop :=
  (l:ℝ) ≤ (scale:ℝ)*h6PartialProduct a ∧ (scale:ℝ)*h6PartialProduct a ≤ (u:ℝ)

theorem check_sound {a k l u x y : ℕ} {rs : List ℕ} (hc : check a k rs l u=some (x,y))
    (hcap : a+k≤9699692) (ha : Encloses a l u) : Encloses (a+k) x y := by
  induction k generalizing a l u rs with
  | zero =>
    simp only [check] at hc
    split at hc <;> simp_all [Encloses]
  | succ k ih =>
    have eqv : Certificate90Core.flag (a+1)=true ↔ (a+1).Prime := Certificate83.primeFlag_iff (by omega)
    rw [check.eq_def] at hc
    dsimp only at hc
    split at hc
    · rename_i hf
      have hp := eqv.mp hf
      cases rs with
      | nil => simp at hc
      | cons r rest =>
        dsimp only at hc
        split at hc
        · rename_i hr
          have hb := multiply_bounds hp ha.1 ha.2 hr
          have hstep := partial_step a
          rw [if_pos hp] at hstep
          have hn : Encloses (a+1) (l*numerator (a+1) r/denominator (a+1))
              (u*numerator (a+1) (r+1)/denominator (a+1)+1) := by
            unfold Encloses
            rw [hstep,← mul_assoc]
            exact hb
          convert ih hc (by omega) hn using 1 <;> omega
        · contradiction
    · rename_i hf
      have hp : ¬ (a+1).Prime := fun h => hf (eqv.mpr h)
      have hstep := partial_step a
      simp only [if_neg hp,mul_one] at hstep
      have hn : Encloses (a+1) l u := by simpa only [Encloses,hstep] using ha
      convert ih hc (by omega) hn using 1 <;> omega

theorem blocks_sound {a b l u x y : ℕ} (d : Blocks a b l u x y)
    (hb : b≤9699692) (h : Encloses a l u) : Encloses b x y := by
  have ordered {a b l u x y : ℕ} (dd : Blocks a b l u x y) : a≤b := by
    induction dd with
    | leaf => omega
    | join _ _ i j => exact i.trans j
  induction d with
  | leaf _ _ _ _ _ _ _ hc => exact check_sound hc hb h
  | join _ d2 i j => exact j hb (i ((ordered d2).trans hb) h)

theorem initial : Encloses 0 scale scale := by
  norm_num [Encloses,partial_range]
end TwinBrunSieve.Certificate90H6
