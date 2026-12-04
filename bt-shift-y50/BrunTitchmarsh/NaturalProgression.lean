import BrunTitchmarsh.AffineCRTCounting

/-! Natural progression values and their exact connection to the integer CRT count. -/
namespace BrunTitchmarsh
open Finset

noncomputable def progressionWheelInterval (Q k : ℕ) (a : ℤ) (x y : ℝ) : Finset ℕ :=
  (wheelInterval Q x (x+y)).filter (fun p => Int.ModEq k a p)

theorem mem_progressionWheelInterval {Q k p : ℕ} {a : ℤ} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p ∈ progressionWheelInterval Q k a x y ↔
      x < (p : ℝ) ∧ (p : ℝ) ≤ x+y ∧ p.Coprime Q ∧ Int.ModEq k a p := by
  have hxy : 0 ≤ x+y := by linarith
  simp only [progressionWheelInterval, mem_filter, mem_wheelInterval hx hxy, and_assoc]

def natProgressionValue (k : ℕ) (a n : ℤ) : ℕ := ((k : ℤ)*n+a).toNat

theorem natProgressionValue_cast {k : ℕ} {a n : ℤ} (hn : 0 ≤ (k : ℤ)*n+a) :
    (natProgressionValue k a n : ℤ) = (k : ℤ)*n+a := Int.toNat_of_nonneg hn

theorem natProgressionValue_real {k : ℕ} {a n : ℤ} (hn : 0 ≤ (k : ℤ)*n+a) :
    (natProgressionValue k a n : ℝ) = (k : ℝ)*n+a := by
  exact_mod_cast natProgressionValue_cast hn

theorem progression_value_nonneg {Q k L : ℕ} (hk : 0 < k) {a n : ℤ} {x y : ℝ}
    (hx : 0 ≤ x) (hn : n ∈ progressionWheelMultiples Q k L a x y) :
    0 ≤ (k : ℤ)*n+a := by
  have h := (mem_progressionWheelMultiples hk).mp hn |>.1
  exact_mod_cast (hx.trans h.le)

theorem progression_multipleCount_eq {Q k L : ℕ} (hk : 0 < k) (a : ℤ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    multipleCount (progressionWheelInterval Q k a x y) L =
      (progressionWheelMultiples Q k L a x y).card := by
  unfold multipleCount
  symm
  apply card_bij (fun n _ => natProgressionValue k a n)
  · intro n hn
    have hn0 := progression_value_nonneg hk hx hn
    have hz := natProgressionValue_cast hn0
    have hr := natProgressionValue_real hn0
    obtain ⟨hl,hu,hd,hc⟩ := (mem_progressionWheelMultiples hk).mp hn
    apply mem_filter.mpr
    constructor
    · rw [mem_progressionWheelInterval hx hy, hr]
      refine ⟨hl,hu,?_,?_⟩
      · change Int.gcd (natProgressionValue k a n : ℤ) Q = 1
        rwa [hz]
      · apply Int.modEq_iff_dvd.mpr
        rw [hz]
        exact ⟨n,by ring⟩
    · apply Int.natCast_dvd_natCast.mp
      rwa [hz]
  · intro n hn m hm he
    have hn0 := progression_value_nonneg hk hx hn
    have hm0 := progression_value_nonneg hk hx hm
    have h := congrArg (fun v : ℕ => (v : ℤ)) he
    dsimp only at h
    rw [natProgressionValue_cast hn0, natProgressionValue_cast hm0] at h
    exact mul_left_cancel₀ (by positivity : (k : ℤ) ≠ 0) (add_right_cancel h)
  · intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hl,hu,hc,hmod⟩ := (mem_progressionWheelInterval hx hy).mp hp
    obtain ⟨n,hn⟩ := Int.modEq_iff_dvd.mp hmod
    have he : (k : ℤ)*n+a = p := by linarith
    have hr : (k : ℝ)*n+a = p := by exact_mod_cast he
    refine ⟨n,?_,?_⟩
    · rw [mem_progressionWheelMultiples hk, he, hr]
      exact ⟨hl,hu,Int.natCast_dvd_natCast.mpr hd,hc⟩
    · simp [natProgressionValue,he]

theorem progression_interval_multiple_discrepancy {k Q L : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (hL : 0 < L) (hQk : Q.Coprime k) (hLcop : L.Coprime (k*Q))
    (a : ℤ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(multipleCount (progressionWheelInterval Q k a x y) L : ℝ) -
      density Q*y/((k : ℝ)*L)| < wheelRhoReal Q := by
  rw [progression_multipleCount_eq hk a hx hy]
  exact progression_multiple_discrepancy hk hQ hL hQk hLcop a x hy

end BrunTitchmarsh
