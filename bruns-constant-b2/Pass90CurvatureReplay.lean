import Pass90CurvatureCore
import Pass72LogFinite
import Pass83TallySound

namespace TwinBrunSieve.Certificate90Curve
open Certificate71 Certificate72

noncomputable def value (a : ℕ) : ℝ := curveSum (fun p => Real.log p) a

private theorem selected_iff {p : ℕ} (hp : 5<p) (hcap : p≤9699692) :
    selected p=true ↔ p.Prime := by
  have he : Certificate90Core.flag p=true ↔ p.Prime := Certificate83.primeFlag_iff hcap
  simp only [selected,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,he]
  constructor
  · exact And.right
  · intro h
    have hd (q : ℕ) (h1 : 1<q) (h2 : q<p) : p%q≠0 := by
      intro hm
      have hh := (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero hm)
      omega
    exact ⟨⟨⟨h.eq_two_or_odd.resolve_left (by omega),hd 3 (by decide) (by omega)⟩, hd 5 (by decide) hp⟩,h⟩

theorem range_bounds {a k l u : ℕ} (ha : 5≤a) (hcap : a+k≤9699692) :
    let out := addRange a k l u
    ((out.1:ℝ)-l)/10^15 ≤ value (a+k)-value a ∧
    value (a+k)-value a ≤ ((out.2:ℝ)-u)/10^15 := by
  induction k generalizing l u with
  | zero => simp [addRange]
  | succ k ih =>
    have h5 : 5<a+k+1 := by omega
    have he := selected_iff h5 (by omega : a+k+1≤9699692)
    have hs := head_step (fun p => curvature p (Real.log p)) (a+k)
    change value (a+k+1)=value (a+k)+_ at hs
    change _ ≤ value (a+k+1)-value a ∧ value (a+k+1)-value a ≤ _
    rw [hs]
    by_cases hp : (a+k+1).Prime
    · have hf := he.mpr hp
      simp only [addRange,hf,if_true,if_pos (And.intro h5.le hp)]
      have hi := ih (l:=l+lowerCurve (a+k+1)) (u:=u+upperCurve (a+k+1)) (by omega)
      have hc := curve_bounds h5.le (log_bounds (n:=a+k+1) (by omega))
      dsimp only at hi
      push_cast at hi
      constructor <;> linarith only [hi.1,hi.2,hc.1,hc.2]
    · have hf := Bool.eq_false_iff.mpr (fun ht => hp (he.mp ht))
      simpa only [addRange,hf,Bool.false_eq_true,if_false,hp,and_false,add_zero] using
        ih (l:=l) (u:=u) (by omega)

theorem ranges_sound {a b l u : ℕ} (d : Ranges a b l u) (ha : 5≤a) (hb : b≤9699692) :
    (l:ℝ)/10^15 ≤ value b-value a ∧ value b-value a ≤ (u:ℝ)/10^15 := by
  have ordered {a b l u : ℕ} (r : Ranges a b l u) : a≤b := by
    induction r with
    | leaf => omega
    | join _ _ i j => exact i.trans j
  induction d with
  | leaf _ _ _ _ h =>
    have hh := range_bounds (l:=0) (u:=0) ha hb
    simpa only [h,Nat.cast_zero,sub_zero] using hh
  | join r s ih jh =>
    have h := ih ha ((ordered s).trans hb)
    have k := jh (ha.trans (ordered r)) hb
    push_cast
    constructor <;> linarith only [h.1,h.2,k.1,k.2]
end TwinBrunSieve.Certificate90Curve
