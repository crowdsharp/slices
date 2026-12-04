import BrunTitchmarsh.AffineCRTArithmetic

/-! Exact affine-CRT bijection and cardinality for progression wheel multiples. -/
namespace BrunTitchmarsh
open Finset

noncomputable def progressionWheelMultiples (Q k L : ℕ) (a : ℤ) (x y : ℝ) : Finset ℤ :=
  (integerInterval ((x-a)/k) ((x+y-a)/k)).filter
    (fun n => (L : ℤ) ∣ (k : ℤ)*n+a ∧ Int.gcd ((k : ℤ)*n+a) Q = 1)

theorem mem_progressionWheelMultiples {Q k L : ℕ} (hk : 0 < k) {a n : ℤ} {x y : ℝ} :
    n ∈ progressionWheelMultiples Q k L a x y ↔
      x < (k : ℝ)*n+a ∧ (k : ℝ)*n+a ≤ x+y ∧
      (L : ℤ) ∣ (k : ℤ)*n+a ∧ Int.gcd ((k : ℤ)*n+a) Q = 1 := by
  have hkr : (0 : ℝ) < k := by positivity
  simp only [progressionWheelMultiples, mem_filter, mem_integerInterval,
    div_lt_iff₀ hkr, le_div_iff₀ hkr]
  constructor
  · rintro ⟨⟨hl,hu⟩,hd,hc⟩
    exact ⟨by nlinarith,by nlinarith,hd,hc⟩
  · rintro ⟨hl,hu,hd,hc⟩
    exact ⟨⟨by nlinarith,by nlinarith⟩,hd,hc⟩

noncomputable def affineCRTLeft (k L : ℕ) (a n0 : ℤ) (x : ℝ) : ℝ :=
  (x-a-(k : ℝ)*n0)/((k : ℝ)*L)

theorem affineCRT_interval_iff {k L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (a n0 m : ℤ) (x y : ℝ) :
    (x < (k : ℝ)*(n0+(L : ℤ)*m : ℤ)+a ∧
      (k : ℝ)*(n0+(L : ℤ)*m : ℤ)+a ≤ x+y) ↔
    (affineCRTLeft k L a n0 x < (m : ℝ) ∧
      (m : ℝ) ≤ affineCRTLeft k L a n0 x+y/((k : ℝ)*L)) := by
  have hd : (0 : ℝ) < (k : ℝ)*L := by positivity
  unfold affineCRTLeft
  rw [show (x-(a : ℝ)-(k : ℝ)*n0)/((k : ℝ)*L)+y/((k : ℝ)*L) =
    (x+y-a-(k : ℝ)*n0)/((k : ℝ)*L) by ring]
  rw [div_lt_iff₀ hd, le_div_iff₀ hd]
  push_cast
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> nlinarith

theorem affineCRT_mem_iff {k Q L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (hkL : k.Coprime L) (hkLQ : (k*L).Coprime Q) {a n0 s : ℤ}
    (hbase : (L : ℤ) ∣ (k : ℤ)*n0+a)
    (hs : Int.ModEq Q (((k*L : ℕ) : ℤ)*s) ((k : ℤ)*n0+a)) (m : ℤ) (x y : ℝ) :
    m ∈ shiftedWheelInterval Q s (affineCRTLeft k L a n0 x)
        (affineCRTLeft k L a n0 x+y/((k : ℝ)*L)) ↔
      n0+(L : ℤ)*m ∈ progressionWheelMultiples Q k L a x y := by
  rw [mem_shiftedWheelInterval, mem_progressionWheelMultiples hk]
  have hi := affineCRT_interval_iff hk hL a n0 m x y
  have hg := affine_gcd_iff hkLQ hs m
  have hd := (affine_dvd_iff hkL hbase).mpr ⟨m,rfl⟩
  constructor
  · rintro ⟨hl,hu,hc⟩
    exact ⟨(hi.mpr ⟨hl,hu⟩).1,(hi.mpr ⟨hl,hu⟩).2,hd,hg.mpr hc⟩
  · rintro ⟨hl,hu,_,hc⟩
    exact ⟨(hi.mp ⟨hl,hu⟩).1,(hi.mp ⟨hl,hu⟩).2,hg.mp hc⟩

theorem progressionWheelMultiples_eq_image {k Q L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (hkL : k.Coprime L) (hkLQ : (k*L).Coprime Q) {a n0 s : ℤ}
    (hbase : (L : ℤ) ∣ (k : ℤ)*n0+a)
    (hs : Int.ModEq Q (((k*L : ℕ) : ℤ)*s) ((k : ℤ)*n0+a)) (x y : ℝ) :
    progressionWheelMultiples Q k L a x y =
      (shiftedWheelInterval Q s (affineCRTLeft k L a n0 x)
        (affineCRTLeft k L a n0 x+y/((k : ℝ)*L))).image (fun m => n0+(L : ℤ)*m) := by
  ext n
  rw [mem_image]
  constructor
  · intro hn
    have hd := (mem_progressionWheelMultiples hk).mp hn |>.2.2.1
    obtain ⟨m,rfl⟩ := (affine_dvd_iff hkL hbase).mp hd
    exact ⟨m,(affineCRT_mem_iff hk hL hkL hkLQ hbase hs m x y).mpr hn,rfl⟩
  · rintro ⟨m,hm,rfl⟩
    exact (affineCRT_mem_iff hk hL hkL hkLQ hbase hs m x y).mp hm

theorem affineCRT_bijOn {k Q L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (hkL : k.Coprime L) (hkLQ : (k*L).Coprime Q) {a n0 s : ℤ}
    (hbase : (L : ℤ) ∣ (k : ℤ)*n0+a)
    (hs : Int.ModEq Q (((k*L : ℕ) : ℤ)*s) ((k : ℤ)*n0+a)) (x y : ℝ) :
    Set.BijOn (fun m : ℤ => n0+(L : ℤ)*m)
      (↑(shiftedWheelInterval Q s (affineCRTLeft k L a n0 x)
        (affineCRTLeft k L a n0 x+y/((k : ℝ)*L))) : Set ℤ)
      (↑(progressionWheelMultiples Q k L a x y) : Set ℤ) := by
  refine ⟨?_,(affine_index_injective hL n0).injOn,?_⟩
  · intro m hm
    exact (affineCRT_mem_iff hk hL hkL hkLQ hbase hs m x y).mp hm
  · intro n hn
    have hd := (mem_progressionWheelMultiples hk).mp hn |>.2.2.1
    obtain ⟨m,rfl⟩ := (affine_dvd_iff hkL hbase).mp hd
    exact ⟨m,(affineCRT_mem_iff hk hL hkL hkLQ hbase hs m x y).mpr hn,rfl⟩

theorem progressionWheelMultiples_card_eq {k Q L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (hkL : k.Coprime L) (hkLQ : (k*L).Coprime Q) {a n0 s : ℤ}
    (hbase : (L : ℤ) ∣ (k : ℤ)*n0+a)
    (hs : Int.ModEq Q (((k*L : ℕ) : ℤ)*s) ((k : ℤ)*n0+a)) (x y : ℝ) :
    (progressionWheelMultiples Q k L a x y).card =
      (shiftedWheelInterval Q s (affineCRTLeft k L a n0 x)
        (affineCRTLeft k L a n0 x+y/((k : ℝ)*L))).card := by
  rw [progressionWheelMultiples_eq_image hk hL hkL hkLQ hbase hs,
    card_image_of_injective _ (affine_index_injective hL n0)]

theorem progression_multiple_error_transfer {k Q L : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (hL : 0 < L) (hQk : Q.Coprime k) (hLcop : L.Coprime (k*Q)) {B : ℝ}
    (herror : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → |intervalError Q u v| < B)
    (a : ℤ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    |((progressionWheelMultiples Q k L a x y).card : ℝ) - density Q*y/((k : ℝ)*L)| < B := by
  obtain ⟨n0,s,hbase,hs⟩ := exists_affineCRT_parameters hQk hLcop a
  have hkL := (Nat.coprime_mul_iff_right.mp hLcop).1.symm
  have hkLQ : (k*L).Coprime Q :=
    Nat.coprime_mul_iff_left.mpr ⟨hQk.symm,(Nat.coprime_mul_iff_right.mp hLcop).2⟩
  rw [progressionWheelMultiples_card_eq hk hL hkL hkLQ hbase hs]
  have hy' : 0 ≤ y/((k : ℝ)*L) := div_nonneg hy (by positivity)
  have h := shiftedWheelInterval_error_transfer hQ herror s
    (show affineCRTLeft k L a n0 x ≤ affineCRTLeft k L a n0 x+y/((k : ℝ)*L) by linarith)
  convert h using 1
  congr 1
  ring

theorem progression_multiple_discrepancy {k Q L : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (hL : 0 < L) (hQk : Q.Coprime k) (hLcop : L.Coprime (k*Q))
    (a : ℤ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    |((progressionWheelMultiples Q k L a x y).card : ℝ) - density Q*y/((k : ℝ)*L)| < wheelRhoReal Q :=
  progression_multiple_error_transfer hk hQ hL hQk hLcop
    (fun _ _ hu hv => intervalError_sharp_abs_lt_pos hQ hu hv) a x hy

theorem progression_multiple_discrepancy_210 {k Q L : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (hL : 0 < L) (hQk : Q.Coprime k) (hLcop : L.Coprime (k*Q)) (hdiv : Q ∣ 210)
    (a : ℤ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    |((progressionWheelMultiples Q k L a x y).card : ℝ) - density Q*y/((k : ℝ)*L)| < (106 : ℝ)/35 :=
  progression_multiple_error_transfer hk hQ hL hQk hLcop
    (fun _ _ hu hv => interval_discrepancy_divisor_210 hQ hdiv hu hv) a x hy

noncomputable def progressionWheelError (Q k L : ℕ) (a : ℤ) (x y : ℝ) : ℝ :=
  ((progressionWheelMultiples Q k L a x y).card : ℝ) - density Q*y/((k : ℝ)*L)

theorem progression_multiple_exact {k Q L : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (hL : 0 < L) (hQk : Q.Coprime k) (hLcop : L.Coprime (k*Q))
    (a : ℤ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ((progressionWheelMultiples Q k L a x y).card : ℝ) =
      density Q*y/((k : ℝ)*L)+progressionWheelError Q k L a x y ∧
    |progressionWheelError Q k L a x y| < wheelRhoReal Q := by
  constructor
  · unfold progressionWheelError
    ring
  · exact progression_multiple_discrepancy hk hQ hL hQk hLcop a x hy

end BrunTitchmarsh
