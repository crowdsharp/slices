import HarborthIntegerPlanarDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

namespace HarborthIntegerPlanarDag.RationalToIntegerHomothetyHarborthAdapter

open HarborthIntegerPlanarDag.Specs

private theorem scale_drawing {n : ℕ} {adj : Fin n → Fin n → Bool} {p : Fin n → Fin 2 → ℝ}
    (hp : IsFaryDrawing adj p) {K : ℝ} (hK : K ≠ 0) :
    IsFaryDrawing adj (fun u i => K * p u i) := by
  let scale (q : Fin 2 → ℝ) (i : Fin 2) := K * q i
  have inj : Function.Injective scale := by
    intro a b heq
    funext i
    exact mul_left_cancel₀ hK (congrFun heq i)
  have mix (a b : Fin 2 → ℝ) (s : ℝ) (i : Fin 2) :
      s * scale a i + (1 - s) * scale b i = K * (s * a i + (1 - s) * b i) := by
    unfold scale
    ring
  change IsFaryDrawing adj (fun u => scale (p u))
  refine ⟨inj.comp hp.1, ?_, ?_⟩
  · intro a b c d hab hcd hne h₁ h₂ s t hs hs' ht ht' hx hy
    simp only [mix] at hx hy
    simpa only [inj.eq_iff] using
      hp.2.1 a b c d hab hcd hne h₁ h₂ s t hs hs' ht ht'
        (mul_left_cancel₀ hK hx) (mul_left_cancel₀ hK hy)
  · intro u v w huv hwu hwv hadj s hs hs' ⟨hx, hy⟩
    rw [mix] at hx hy
    exact hp.2.2 u v w huv hwu hwv hadj s hs hs'
      ⟨mul_left_cancel₀ hK hx, mul_left_cancel₀ hK hy⟩

theorem rat_to_int_homothety_harborth_ok : RationalToIntegerHomothetyHarborthAdapterSpec := by
  classical
  intro n adj ⟨p, r, hdraw, hdist⟩
  let K : ℕ := ∏ uv : Fin n × Fin n, (r uv.1 uv.2).den
  have hK : 0 < K := Finset.prod_pos fun _ _ => Rat.den_pos _
  have clearDen (u v : Fin n) (h : adj u v = true) :
      ∃ l : ℕ, 1 ≤ l ∧ (l : ℝ) = (K : ℝ) * (r u v : ℝ) := by
    let q := r u v
    have hdiv : q.den ∣ K := Finset.dvd_prod_of_mem
      (fun uv : Fin n × Fin n => (r uv.1 uv.2).den) (Finset.mem_univ (u, v))
    obtain ⟨k, hk⟩ := hdiv
    have hnum : 0 < q.num := Rat.num_pos.mpr (hdist u v h).1
    let l := q.num.toNat * k
    have hl : (l : ℝ) = (K : ℝ) * (q : ℝ) := by
      have hnat : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hnum.le
      have hcast : (q.num.toNat : ℝ) = (q.num : ℝ) := by exact_mod_cast hnat
      have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
      rw [show (l : ℝ) = (q.num.toNat : ℝ) * k by simp [l], hcast, hk, Nat.cast_mul, Rat.cast_def]
      field_simp
    have hpos : (0 : ℝ) < l := hl.symm ▸
      mul_pos (Nat.cast_pos.mpr hK) (by exact_mod_cast (hdist u v h).1)
    exact ⟨l, Nat.cast_pos.mp hpos, hl⟩
  let length (u v : Fin n) := if h : adj u v = true then (clearDen u v h).choose else 0
  refine ⟨fun u i => (K : ℝ) * p u i, length,
    scale_drawing hdraw (Nat.cast_ne_zero.mpr hK.ne'), ?_⟩
  intro u v huv
  simp only [length, dite_eq_left huv]
  obtain ⟨hpos, heq⟩ := (clearDen u v huv).choose_spec
  refine ⟨hpos, ?_⟩
  calc
    _ = (K : ℝ) ^ 2 * ((p u 0 - p v 0) ^ 2 + (p u 1 - p v 1) ^ 2) := by ring
    _ = (K : ℝ) ^ 2 * ((r u v : ℝ) ^ 2) := by rw [(hdist u v huv).2]
    _ = _ := by rw [heq]; ring

#print axioms rat_to_int_homothety_harborth_ok

end HarborthIntegerPlanarDag.RationalToIntegerHomothetyHarborthAdapter
