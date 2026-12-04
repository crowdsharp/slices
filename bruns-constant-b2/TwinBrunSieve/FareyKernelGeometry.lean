import TwinBrunSieve.FareyPareto
import TwinBrunSieve.TorusKernelTranslation

/-! Farey support geometry for a real sifting cutoff and genuine primitive
residue centers, including the modulus-one center. -/
namespace TwinBrunSieve

/-- The previous integer-cutoff separation extends to every real cutoff. -/
theorem realFarey_openArcs_disjoint {Q : ℝ} (q r : ℕ) (a b : ℤ)
    (hq : 0 < q) (hr : 0 < r) (hqQ : (q : ℝ) ≤ Q) (hrQ : (r : ℝ) ≤ Q)
    (hne : ((a : ℝ)/(q : ℝ) : AddCircle (1 : ℝ)) ≠ ((b : ℝ)/(r : ℝ) : AddCircle (1 : ℝ))) :
    Disjoint
      (Metric.ball ((a : ℝ)/(q : ℝ) : AddCircle (1 : ℝ)) (fareyRadiusStar Q q))
      (Metric.ball ((b : ℝ)/(r : ℝ) : AddCircle (1 : ℝ)) (fareyRadiusStar Q r)) := by
  have hsep := (fareyRadiusStar_sum_le (by exact_mod_cast hq) (by exact_mod_cast hr) hqQ hrQ).trans
    (rational_circle_separation a b q r hq hr hne)
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have htri := dist_triangle ((a : ℝ)/(q : ℝ) : AddCircle (1 : ℝ)) z
    ((b : ℝ)/(r : ℝ) : AddCircle (1 : ℝ))
  rw [Metric.mem_ball,dist_comm] at hz
  rw [Metric.mem_ball] at hz'
  linarith

theorem primitive_center_denominator_unique {q r : ℕ} [NeZero q] [NeZero r]
    (a : ZMod q) (b : ZMod r) (ha : IsUnit a) (hb : IsUnit b)
    (he : ZMod.toAddCircle a = ZMod.toAddCircle b) : q = r := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hr : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hA : (a.val : ℝ)/q ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hq).mpr (by exact_mod_cast a.val_lt)⟩
  have hB : (b.val : ℝ)/r ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hr).mpr (by exact_mod_cast b.val_lt)⟩
  rw [ZMod.toAddCircle_apply,ZMod.toAddCircle_apply] at he
  have heR : (a.val : ℝ)/q = (b.val : ℝ)/r :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (hp := Real.fact_zero_lt_one) (a := 0)
      (by simpa using hA) (by simpa using hB)).mp he
  have hcross : a.val*r = b.val*q := by exact_mod_cast (div_eq_div_iff hq.ne' hr.ne').mp heR
  have hca : Nat.Coprime a.val q := (ZMod.isUnit_iff_coprime a.val q).mp (by simpa using ha)
  have hcb : Nat.Coprime b.val r := (ZMod.isUnit_iff_coprime b.val r).mp (by simpa using hb)
  apply Nat.dvd_antisymm
  · apply hca.symm.dvd_mul_left.mp
    rw [hcross]
    exact dvd_mul_left q b.val
  · apply hcb.symm.dvd_mul_left.mp
    rw [← hcross]
    exact dvd_mul_left r a.val

theorem same_modulus_farey_disjoint {Q : ℝ} {q : ℕ} [NeZero q]
    (hqQ : (q : ℝ) ≤ Q) (a b : ZMod q) (hab : a ≠ b) :
    Disjoint (Metric.ball (ZMod.toAddCircle a) (fareyRadiusStar Q q))
      (Metric.ball (ZMod.toAddCircle b) (fareyRadiusStar Q q)) := by
  have hne := (ZMod.toAddCircle_injective q).ne hab
  rw [ZMod.toAddCircle_apply,ZMod.toAddCircle_apply] at hne ⊢
  simpa only [Int.cast_natCast] using realFarey_openArcs_disjoint q q a.val b.val
    (NeZero.pos q) (NeZero.pos q) hqQ hqQ hne

theorem cross_modulus_primitive_farey_disjoint {Q : ℝ} {q r : ℕ} [NeZero q] [NeZero r]
    (hqQ : (q : ℝ) ≤ Q) (hrQ : (r : ℝ) ≤ Q) (hqr : q ≠ r)
    (a : ZMod q) (b : ZMod r) (ha : IsUnit a) (hb : IsUnit b) :
    Disjoint (Metric.ball (ZMod.toAddCircle a) (fareyRadiusStar Q q))
      (Metric.ball (ZMod.toAddCircle b) (fareyRadiusStar Q r)) := by
  have hne : ZMod.toAddCircle a ≠ ZMod.toAddCircle b :=
    fun h => hqr (primitive_center_denominator_unique a b ha hb h)
  rw [ZMod.toAddCircle_apply,ZMod.toAddCircle_apply] at hne ⊢
  simpa only [Int.cast_natCast] using realFarey_openArcs_disjoint q r a.val b.val
    (NeZero.pos q) (NeZero.pos r) hqQ hrQ hne

end TwinBrunSieve
