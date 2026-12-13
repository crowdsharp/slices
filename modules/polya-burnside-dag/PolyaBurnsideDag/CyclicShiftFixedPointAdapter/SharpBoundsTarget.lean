import PolyaBurnsideDag.Specs
import Mathlib.Dynamics.PeriodicPts.Defs

open PolyaBurnsideDag.Specs

namespace PolyaBurnsideDag.CyclicShiftFixedPointAdapter

theorem cyclic_shift_fixed_point_ok : CyclicShiftFixedPointAdapterSpec := by
  classical
  intro n k r hn
  let d := Nat.gcd r n
  have hd : 0 < d := Nat.gcd_pos_of_pos_right r (by omega)
  have hdn : d ∣ n := Nat.gcd_dvd_right r n
  have hdr : d ∣ r := Nat.gcd_dvd_left r n
  have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
  let reduce (i : Fin n) : Fin d := ⟨i.val % d, Nat.mod_lt _ hd⟩
  let embed (j : Fin d) : Fin n := j.castLE hdle
  let W := Fin n → Fin k
  let rotate : W → W := cyclicShiftWord n k 1 hn
  have hiter (s : ℕ) (w : W) : rotate^[s] w = cyclicShiftWord n k s hn w := by
    induction s with
    | zero =>
      funext i
      have hidx : (⟨(i.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i :=
        Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
      exact (congrArg w hidx).symm
    | succ s ih =>
      rw [Function.iterate_succ_apply', ih]
      funext i
      apply congrArg w
      apply Fin.ext
      change (((i.val + 1) % n + s) % n) = (i.val + (s + 1)) % n
      rw [Nat.mod_add_mod]
      congr 1
      omega
  let fixed := Finset.univ.filter (fun w : W => cyclicShiftWord n k r hn w = w)
  let expand (w : Fin d → Fin k) : W := fun i => w (reduce i)
  have hExpand (w : Fin d → Fin k) : expand w ∈ fixed := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    funext i
    apply congrArg w
    apply Fin.ext
    change (i.val + r) % n % d = i.val % d
    rw [Nat.mod_mod_of_dvd _ hdn, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdr, Nat.add_zero,
      Nat.mod_mod]
  have hrestrict (w : W) (hw : w ∈ fixed) (i : Fin n) : w (embed (reduce i)) = w i := by
    have hrp : Function.IsPeriodicPt rotate r w := by
      change rotate^[r] w = w
      rw [hiter]
      exact (Finset.mem_filter.mp hw).2
    have hnp : Function.IsPeriodicPt rotate n w := by
      change rotate^[n] w = w
      rw [hiter]
      funext j
      apply congrArg w
      apply Fin.ext
      change (j.val + n) % n = j.val
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hperiod : Function.IsPeriodicPt rotate (d * (i.val / d)) w :=
      (hrp.gcd hnp).mul_const _
    change rotate^[d * (i.val / d)] w = w at hperiod
    rw [hiter] at hperiod
    have h := congrFun hperiod (embed (reduce i))
    have hidx : (⟨((embed (reduce i)).val + d * (i.val / d)) % n,
        Nat.mod_lt _ (by omega)⟩ : Fin n) = i := by
      apply Fin.ext
      change (i.val % d + d * (i.val / d)) % n = i.val
      rw [Nat.mod_add_div, Nat.mod_eq_of_lt i.isLt]
    change w ⟨((embed (reduce i)).val + d * (i.val / d)) % n, Nat.mod_lt _ (by omega)⟩ =
      w (embed (reduce i)) at h
    rw [hidx] at h
    exact h.symm
  change fixed.card = _
  have hBij : (Finset.univ : Finset (Fin d → Fin k)).card = fixed.card := by
    refine Finset.card_bij (fun w _ => expand w) (fun w _ => hExpand w) ?_ ?_
    · intro u _ v _ huv
      funext j
      have h := congrFun huv (embed j)
      have hidx : reduce (embed j) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      simpa only [expand, hidx] using h
    · intro w hw
      exact ⟨fun j => w (embed j), Finset.mem_univ _, funext (hrestrict w hw)⟩
  rw [← hBij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

#print axioms cyclic_shift_fixed_point_ok

end PolyaBurnsideDag.CyclicShiftFixedPointAdapter
