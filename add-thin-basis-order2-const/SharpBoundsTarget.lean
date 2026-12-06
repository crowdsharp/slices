/- SharpBounds Locked Spec: add-thin-basis-order2-const
   Thin Additive Basis of Order 2 Density Constant c (|A cap [1,N]| <= c sqrt(N))
   Formula: Order-2 additive basis A of N with limsup |A cap [1,N]| / sqrt(N) <= c
   Domain:  Additive bases of order 2 -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Canonical target predicate for `add-thin-basis-order2-const` (audit & refine Mathlib signature before unlocking). -/
def AddThinBasisOrder2ConstBoundAt (C actual : ℝ) : Prop :=
  actual ≤ C

end SharpBounds

namespace SharpBounds

/-- Numbers with at most `k` base-four digits, each zero or one. -/
def binaryDigitMask : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => ((binaryDigitMask k).image (fun a => 4 * a)) ∪
    ((binaryDigitMask k).image (fun a => 4 * a + 1))

private theorem mem_mask_succ {k n : ℕ} : n ∈ binaryDigitMask (k + 1) ↔
    ∃ a ∈ binaryDigitMask k, n = 4 * a ∨ n = 4 * a + 1 := by
  simp only [binaryDigitMask, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, ha, Or.inl rfl⟩
    · exact ⟨a, ha, Or.inr rfl⟩
  · rintro ⟨a, ha, rfl | rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩

private theorem zero_mem_mask (k : ℕ) : 0 ∈ binaryDigitMask k := by
  induction k with
  | zero => simp [binaryDigitMask]
  | succ k ih => exact mem_mask_succ.mpr ⟨0, ih, Or.inl (by decide)⟩

private theorem mask_truncate {k j n : ℕ} (hsmall : n < 4 ^ k) (hn : n ∈ binaryDigitMask j) :
    n ∈ binaryDigitMask k := by
  induction k generalizing j n with
  | zero =>
    have h : n = 0 := by simpa using hsmall
    subst n
    exact zero_mem_mask 0
  | succ k ih =>
    cases j with
    | zero =>
      have h : n = 0 := by simpa [binaryDigitMask] using hn
      subst n
      exact zero_mem_mask (k + 1)
    | succ j =>
      obtain ⟨a, ha, rfl | rfl⟩ := mem_mask_succ.mp hn
      · have hs : a < 4 ^ k := by rw [pow_succ] at hsmall; omega
        exact mem_mask_succ.mpr ⟨a, ih hs ha, Or.inl rfl⟩
      · have hs : a < 4 ^ k := by rw [pow_succ] at hsmall; omega
        exact mem_mask_succ.mpr ⟨a, ih hs ha, Or.inr rfl⟩

private theorem mask_card (k : ℕ) : (binaryDigitMask k).card ≤ 2 ^ k := by
  induction k with
  | zero => simp [binaryDigitMask]
  | succ k ih =>
    rw [binaryDigitMask, pow_succ]
    exact (Finset.card_union_le _ _).trans (by
      have h₀ : ((binaryDigitMask k).image (fun a => 4 * a)).card ≤ 2 ^ k := Finset.card_image_le.trans ih
      have h₁ : ((binaryDigitMask k).image (fun a => 4 * a + 1)).card ≤ 2 ^ k := Finset.card_image_le.trans ih
      omega)

private theorem mask_split {k n : ℕ} (hn : n < 4 ^ k) :
    ∃ a ∈ binaryDigitMask k, ∃ b ∈ binaryDigitMask k, n = a + 2 * b := by
  induction k generalizing n with
  | zero =>
    have hz : n = 0 := by simpa using hn
    exact ⟨0, zero_mem_mask 0, 0, zero_mem_mask 0, by omega⟩
  | succ k ih =>
    have hq : n / 4 < 4 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr
      simpa only [pow_succ] using hn
    obtain ⟨a, ha, b, hb, hab⟩ := ih hq
    let d := n % 4
    let u := d % 2
    let v := d / 2
    have hu : u = 0 ∨ u = 1 := by dsimp [u]; omega
    have hv : v = 0 ∨ v = 1 := by dsimp [v, d]; omega
    have e : n = 4 * (n / 4) + u + 2 * v := by dsimp [u, v, d]; omega
    refine ⟨4 * a + u, mem_mask_succ.mpr ⟨a, ha, ?_⟩,
      4 * b + v, mem_mask_succ.mpr ⟨b, hb, ?_⟩, by omega⟩
    · rcases hu with h | h <;> rw [h] <;> simp
    · rcases hv with h | h <;> rw [h] <;> simp

def digitBasisSet : Set ℕ := {n | ∃ k : ℕ, n ∈ binaryDigitMask k ∨
  ∃ b ∈ binaryDigitMask k, n = 2 * b}

private theorem four_pow_large (X : ℕ) : X < 4 ^ (X + 1) := by
  induction X with
  | zero => decide
  | succ n ih =>
    change n + 1 < 4 ^ ((n + 1) + 1)
    rw [pow_succ]
    omega

theorem digitBasis_represents (n : ℕ) : ∃ a ∈ digitBasisSet, ∃ b ∈ digitBasisSet, a + b = n := by
  obtain ⟨a, ha, b, hb, eq⟩ := mask_split (four_pow_large n)
  exact ⟨a, ⟨n + 1, Or.inl ha⟩, 2 * b, ⟨n + 1, Or.inr ⟨b, hb, rfl⟩⟩, eq.symm⟩

noncomputable def thinBasisPrefix (A : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X + 1)).filter (· ∈ A)

private theorem count_prefix {X j k : ℕ} (hx : X < 4 ^ j) (hy : X < 2 * 4 ^ k) :
    (thinBasisPrefix digitBasisSet X).card ≤ 2 ^ j + 2 ^ k := by
  classical
  have hsub : thinBasisPrefix digitBasisSet X ⊆
      binaryDigitMask j ∪ ((binaryDigitMask k).image (fun b => 2 * b)) := by
    intro n hn
    simp only [thinBasisPrefix, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨j', ha | ⟨b, hb, rfl⟩⟩ := hn.2
    · exact Finset.mem_union_left _ (mask_truncate (by omega) ha)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, mask_truncate (by omega) hb, rfl⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add (mask_card j) (Finset.card_image_le.trans (mask_card k))))

private theorem two_pow_sq (k : ℕ) : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul, ← pow_mul, mul_comm k]

theorem digitBasis_count (X : ℕ) (hX : 1 ≤ X) :
    ((thinBasisPrefix digitBasisSet X).card : ℝ) ≤ 3 * Real.sqrt (X : ℝ) := by
  have hex : ∃ k : ℕ, X < 4 ^ (k + 1) := ⟨X, four_pow_large X⟩
  let k := Nat.find hex
  have hhi : X < 4 ^ (k + 1) := Nat.find_spec hex
  have hlo : 4 ^ k ≤ X := by
    by_cases hz : k = 0
    · simpa only [hz, pow_zero] using hX
    have hs : 1 ≤ k := by omega
    have hl : k - 1 < Nat.find hex := by change k - 1 < k; omega
    have hmin := Nat.find_min hex hl
    exact Nat.le_of_not_gt (by simpa only [Nat.sub_add_cancel hs] using hmin)
  by_cases hs : X < 2 * 4 ^ k
  · have hc := count_prefix hhi hs
    rw [pow_succ] at hc
    have hcR : ((thinBasisPrefix digitBasisSet X).card : ℝ) ≤ 3 * (2 : ℝ) ^ k := by
      exact_mod_cast (show (thinBasisPrefix digitBasisSet X).card ≤ 3 * 2 ^ k by omega)
    have hsqrt : (2 : ℝ) ^ k ≤ Real.sqrt (X : ℝ) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      rw [two_pow_sq]
      exact_mod_cast hlo
    linarith only [hcR, hsqrt]
  · have hc := count_prefix hhi (show X < 2 * 4 ^ (k + 1) by omega)
    rw [pow_succ] at hc
    have hcR : ((thinBasisPrefix digitBasisSet X).card : ℝ) ≤ 4 * (2 : ℝ) ^ k := by
      exact_mod_cast (show (thinBasisPrefix digitBasisSet X).card ≤ 4 * 2 ^ k by omega)
    have hxR : 2 * (4 : ℝ) ^ k ≤ (X : ℝ) := by exact_mod_cast Nat.le_of_not_gt hs
    have hsqrt : 4 * (2 : ℝ) ^ k / 3 ≤ Real.sqrt (X : ℝ) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      rw [div_pow, mul_pow, two_pow_sq]
      norm_num
      nlinarith only [hxR, show 0 ≤ (4 : ℝ) ^ k by positivity]
    linarith only [hcR, hsqrt]

structure ThinBasisCertificate where
  basis : Set ℕ
  coefficient : ℝ
  represents : ∀ n : ℕ, ∃ a ∈ basis, ∃ b ∈ basis, a + b = n
  counting : ∀ X : ℕ, 1 ≤ X → ((thinBasisPrefix basis X).card : ℝ) ≤ coefficient * Real.sqrt X

noncomputable def checkedThinBasis : ThinBasisCertificate := ⟨digitBasisSet, 3, digitBasis_represents, digitBasis_count⟩

theorem digit_basis_coefficient : AddThinBasisOrder2ConstBoundAt 3 checkedThinBasis.coefficient := by
  exact le_rfl

end SharpBounds

#print axioms SharpBounds.digit_basis_coefficient


namespace SharpBounds

attribute [local instance] Classical.propDecidable

/-- Airtight Mathlib-bound spec: Cassels / Hofmeister / Blomer thin order-2 additive basis
    density constant `c`: there exists `A ⊆ ℕ` with `A + A` covering all sufficiently large `n`
    such that `limsup_{N → ∞} |A ∩ {0..N}| / √N ≤ c` (known `c ≤ 1.871`; trivial lower `√2 ≈ 1.4142`). -/
def AddThinBasisOrder2ConstBound (c : ℝ) : Prop :=
  ∃ A : Set ℕ, (∃ N0 : ℕ, ∀ n ≥ N0, ∃ a ∈ A, ∃ b ∈ A, a + b = n) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N →
      (((Finset.Icc 0 N).filter (fun a => by classical exact a ∈ A)).card : ℝ) / Real.sqrt (N : ℝ) ≤ c + ε

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.AddThinBasisOrder2ConstBound 3 := by
  classical
  refine ⟨SharpBounds.digitBasisSet, ⟨0, fun n _ => SharpBounds.digitBasis_represents n⟩, ?_⟩
  intro ε hε
  refine ⟨1, ?_⟩
  intro N hN
  have h := SharpBounds.digitBasis_count N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb := (div_le_iff₀ (Real.sqrt_pos.2 hN0)).mpr h
  have hb' := hb.trans (show (3 : ℝ) ≤ 3 + ε by linarith)
  simpa only [SharpBounds.thinBasisPrefix, Nat.range_succ_eq_Icc_zero] using hb'

#print axioms SharpBounds.target_bound
