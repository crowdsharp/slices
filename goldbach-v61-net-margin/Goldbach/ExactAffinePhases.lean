import Goldbach.LocalizedWheelCertificates
import Mathlib.Data.ZMod.Basic

/-! Computable affine phases and exact period-plus-remainder counts. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

def affinePhaseRoot (d r v m : ℕ) : ℕ :=
  (((v : ZMod m)-(r : ZMod m))*(d : ZMod m)⁻¹).val

def residuePeriodCount (m a L : ℕ) : ℕ := L/m + if a < L%m then 1 else 0

def affinePhaseHits (d r v m L : ℕ) : ℕ :=
  residuePeriodCount m (affinePhaseRoot d r v m) L

theorem affinePhaseRoot_lt (d r v : ℕ) {m : ℕ} (hm : 0 < m) :
    affinePhaseRoot d r v m < m := by
  letI : NeZero m := ⟨hm.ne'⟩
  exact ZMod.val_lt _

theorem affinePhaseRoot_spec (d r v : ℕ) {m : ℕ} (hm : 0 < m) (hd : d.Coprime m) :
    Nat.ModEq m (d*affinePhaseRoot d r v m+r) v := by
  letI : NeZero m := ⟨hm.ne'⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
  push_cast
  unfold affinePhaseRoot
  rw [ZMod.natCast_zmod_val]
  calc
    _ = ((v : ZMod m)-r)*((d : ZMod m)*(d : ZMod m)⁻¹)+r := by ring
    _ = v := by rw [ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime d m).mpr hd)]; ring

theorem affine_mod_iff_phase (d r v t : ℕ) {m : ℕ} (hm : 0 < m) (hd : d.Coprime m) :
    (d*t+r)%m=v%m ↔ t%m=affinePhaseRoot d r v m := by
  have hs := affinePhaseRoot_spec d r v hm hd
  have ha := affinePhaseRoot_lt d r v hm
  constructor
  · intro h
    have he : Nat.ModEq m (d*t+r) (d*affinePhaseRoot d r v m+r) := h.trans hs.symm
    have hc := Nat.ModEq.add_right_cancel (Nat.ModEq.refl r) he
    have ht := Nat.ModEq.cancel_left_of_coprime hd.symm hc
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt ha] using ht
  · intro h
    have ht : Nat.ModEq m t (affinePhaseRoot d r v m) := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt ha] using h
    exact ((ht.mul_left d).add_right r).trans hs

theorem affine_filter_card_eq_phase_hits (d r v L : ℕ) {m : ℕ}
    (hm : 0 < m) (hd : d.Coprime m) :
    ((Finset.range L).filter (fun t => (d*t+r)%m=v%m)).card = affinePhaseHits d r v m L := by
  have he : (Finset.range L).filter (fun t => (d*t+r)%m=v%m) =
      (Finset.range L).filter (fun t => t%m=affinePhaseRoot d r v m) := by
    apply Finset.filter_congr
    intro t _
    exact affine_mod_iff_phase d r v t hm hd
  rw [he]
  simpa only [Nat.count_eq_card_filter_range,affinePhaseHits,residuePeriodCount] using
    TwinJacobsthal.residue_count_exact (affinePhaseRoot_lt d r v hm) L

theorem residuePeriodCount_of_short {m L : ℕ} (hL : L < m) (a : ℕ) :
    residuePeriodCount m a L = if a < L then 1 else 0 := by
  simp [residuePeriodCount,Nat.div_eq_of_lt hL,Nat.mod_eq_of_lt hL]

theorem affinePhaseHits_eq_zero_of_le_root (d r v : ℕ) {m L : ℕ}
    (hm : 0 < m) (hL : L ≤ affinePhaseRoot d r v m) : affinePhaseHits d r v m L = 0 := by
  unfold affinePhaseHits
  rw [residuePeriodCount_of_short (hL.trans_lt (affinePhaseRoot_lt d r v hm)),if_neg (by omega)]

theorem left_filter_card_eq_phase_hits (d r L : ℕ) {m : ℕ}
    (hm : 0 < m) (hd : d.Coprime m) :
    ((Finset.range L).filter (fun t => m ∣ d*t+r)).card = affinePhaseHits d r 0 m L := by
  simpa only [Nat.zero_mod, Nat.dvd_iff_mod_eq_zero] using affine_filter_card_eq_phase_hits d r 0 L hm hd

theorem right_filter_card_eq_phase_hits (N c d r L : ℕ) {m : ℕ}
    (hm : 0 < m) (hd : (c*d).Coprime m) (hw : ∀ t < L, c*(d*t+r) ≤ N) :
    ((Finset.range L).filter (fun t => m ∣ N-c*(d*t+r))).card =
      affinePhaseHits (c*d) (c*r) N m L := by
  have he : (Finset.range L).filter (fun t => m ∣ N-c*(d*t+r)) =
      (Finset.range L).filter (fun t => ((c*d)*t+c*r)%m=N%m) := by
    apply Finset.filter_congr
    intro t ht
    rw [← Nat.modEq_iff_dvd' (hw t (Finset.mem_range.mp ht))]
    have ha : c*(d*t+r) = (c*d)*t+c*r := by ring
    rw [ha]
    rfl
  rw [he]
  exact affine_filter_card_eq_phase_hits (c*d) (c*r) N L hm hd

end SelbergCounting
end Goldbach
