import Goldbach.LogEndpointBounds

/-! Outward log-grid indices at arbitrary positive integer scales. Natural
index conversion is explicitly justified, including negative lower endpoints. -/
set_option Elab.async false
namespace Goldbach
namespace LogGridDP
open FixedPoint

structure Grid where
  scale : ℤ
  num : ℤ
  den : ℤ
  scale_pos : 0 < scale
  num_pos : 0 < num
  den_pos : 0 < den

noncomputable def delta (g : Grid) : ℝ := (g.num : ℝ)/(g.den : ℝ)
def lowerIndex (g : Grid) (I : Interval) : ℕ := (I.lo*g.den/(g.num*g.scale)).toNat
def upperIndex (g : Grid) (I : Interval) : ℕ := (ceilDiv (I.hi*g.den) (g.num*g.scale)).toNat

theorem delta_pos (g : Grid) : 0 < delta g :=
  div_pos (by exact_mod_cast g.num_pos) (by exact_mod_cast g.den_pos)

theorem lowerIndex_sound (g : Grid) {I : Interval} {x : ℝ}
    (hx : Contains g.scale I x) (hx0 : 0 ≤ x) : delta g*(lowerIndex g I : ℝ) ≤ x := by
  by_cases hq : 0 ≤ I.lo*g.den/(g.num*g.scale)
  · have he : (lowerIndex g I : ℤ) = I.lo*g.den/(g.num*g.scale) := Int.toNat_of_nonneg hq
    have hf := floorDiv_mul_le (I.lo*g.den) (mul_pos g.num_pos g.scale_pos)
    rw [← he] at hf
    have hfR : (lowerIndex g I : ℝ)*((g.num : ℝ)*(g.scale : ℝ)) ≤ (I.lo : ℝ)*(g.den : ℝ) := by
      exact_mod_cast hf
    have hs : (0 : ℝ) < g.scale := by exact_mod_cast g.scale_pos
    have hd : (0 : ℝ) < g.den := by exact_mod_cast g.den_pos
    unfold delta
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hd).mpr
    apply (mul_le_mul_left hs).mp
    calc
      _ = (lowerIndex g I : ℝ)*((g.num : ℝ)*(g.scale : ℝ)) := by ring
      _ ≤ (I.lo : ℝ)*(g.den : ℝ) := hfR
      _ ≤ ((g.scale : ℝ)*x)*(g.den : ℝ) := mul_le_mul_of_nonneg_right hx.1 hd.le
      _ = _ := by ring
  · have hz : lowerIndex g I = 0 := by unfold lowerIndex; omega
    simpa only [hz,Nat.cast_zero,mul_zero] using hx0

theorem upperIndex_sound (g : Grid) {I : Interval} {x : ℝ}
    (hx : Contains g.scale I x) : x ≤ delta g*(upperIndex g I : ℝ) := by
  have hc := le_ceilDiv_mul (I.hi*g.den) (mul_pos g.num_pos g.scale_pos)
  have hn : ceilDiv (I.hi*g.den) (g.num*g.scale) ≤ (upperIndex g I : ℤ) := by
    unfold upperIndex
    omega
  have ht := hc.trans (mul_le_mul_of_nonneg_right hn (mul_pos g.num_pos g.scale_pos).le)
  have htR : (I.hi : ℝ)*(g.den : ℝ) ≤ (upperIndex g I : ℝ)*((g.num : ℝ)*(g.scale : ℝ)) := by
    exact_mod_cast ht
  have hs : (0 : ℝ) < g.scale := by exact_mod_cast g.scale_pos
  have hd : (0 : ℝ) < g.den := by exact_mod_cast g.den_pos
  unfold delta
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hd).mpr
  apply (mul_le_mul_left hs).mp
  calc
    _ = ((g.scale : ℝ)*x)*(g.den : ℝ) := by ring
    _ ≤ (I.hi : ℝ)*(g.den : ℝ) := mul_le_mul_of_nonneg_right hx.2 hd.le
    _ ≤ (upperIndex g I : ℝ)*((g.num : ℝ)*(g.scale : ℝ)) := htR
    _ = _ := by ring

theorem indices_ordered (g : Grid) {I : Interval} {x : ℝ}
    (hx : Contains g.scale I x) (hx0 : 0 ≤ x) : lowerIndex g I ≤ upperIndex g I := by
  have h := (lowerIndex_sound g hx hx0).trans (upperIndex_sound g hx)
  exact_mod_cast (mul_le_mul_left (delta_pos g)).mp h

theorem lowerIndex_ge_one (g : Grid) {I : Interval}
    (h : g.num*g.scale ≤ I.lo*g.den) : 1 ≤ lowerIndex g I := by
  have hq : (1 : ℤ) ≤ I.lo*g.den/(g.num*g.scale) :=
    (Int.le_ediv_iff_mul_le (mul_pos g.num_pos g.scale_pos)).mpr (by simpa using h)
  unfold lowerIndex
  omega

theorem upperIndex_mono (g : Grid) {I J : Interval} (h : I.hi ≤ J.hi) :
    upperIndex g I ≤ upperIndex g J := by
  apply Int.toNat_le_toNat
  exact ceilDiv_mono_num (mul_le_mul_of_nonneg_right h g.den_pos.le) (mul_pos g.num_pos g.scale_pos)

end LogGridDP
end Goldbach
