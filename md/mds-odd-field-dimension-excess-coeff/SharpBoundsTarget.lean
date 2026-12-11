import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MdsOddFieldDimensionExcessCoeffBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MdsOddFieldDimensionExcessCoeffBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/md/mds-odd-field-dimension-excess-coeff/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Odd-Field MDS Code Length Excess Slope Above q + 1 (n ≤ q + 1 + C · (k − 2)) (`mds-odd-field-dimension-excess-coeff`):
    Slope C in n ≤ q + 1 + C(k − 2) for [n, k] linear MDS codes over odd finite fields. -/
def MdsOddFieldDimensionExcessCoeffBound (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (F : Type) [Field F] [Fintype F] (n k : ℕ) (G : Matrix (Fin k) (Fin n) F),
    Odd (Fintype.card F) → 2 ≤ k → k + 1 ≤ Fintype.card F → k ≤ n →
    (∀ cols : Fin k ↪ Fin n, Matrix.det (G.submatrix id cols) ≠ 0) →
    (n : ℝ) ≤ (Fintype.card F : ℝ) + 1 + C * ((k : ℝ) - 2)

private theorem mdsLength (F : Type) [Field F] [Fintype F] (n k : ℕ)
    (G : Matrix (Fin k) (Fin n) F) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hG : ∀ e : Fin k ↪ Fin n, Matrix.det (G.submatrix id e) ≠ 0) :
    n ≤ Fintype.card F + k - 1 := by
  classical
  let base : Fin k ↪ Fin n := ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩
  let extra (j : Fin (n-k)) : Fin n := ⟨k + j.val, by have := j.isLt; omega⟩
  have hex (j : Fin (n-k)) : (extra j).val = k + j.val := rfl
  have hbase (i : Fin k) : (base i).val = i.val := rfl
  let B := G.submatrix id base
  let M := B⁻¹ * G
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr (hG base)
  have hinv : B⁻¹.det ≠ 0 := by
    have hh := Matrix.det_nonsing_inv_mul_det B hB
    intro h
    rw [h, zero_mul] at hh
    exact zero_ne_one hh
  have hminor (e : Fin k ↪ Fin n) : (M.submatrix id e).det ≠ 0 := by
    have hmat : M.submatrix id e = B⁻¹ * (G.submatrix id e) := by ext i j; rfl
    rw [hmat, Matrix.det_mul]
    exact mul_ne_zero hinv (hG e)
  have hsys (i j : Fin k) : M i (base j) = (1 : Matrix (Fin k) (Fin k) F) i j := by
    have he := congrArg (fun A : Matrix (Fin k) (Fin k) F => A i j) (Matrix.nonsing_inv_mul B hB)
    exact he
  have hnz (r : Fin k) (a : Fin (n-k)) : M r (extra a) ≠ 0 := by
    intro h
    let col (j : Fin k) := if j = r then extra a else base j
    have hc : Function.Injective col := by
      intro i j hij
      have hv := congrArg Fin.val hij
      by_cases hi : i = r <;> by_cases hj : j = r
      · exact hi.trans hj.symm
      · simp only [col, ite_eq_left hi, ite_eq_right hj, hex, hbase] at hv
        have := j.isLt
        omega
      · simp only [col, ite_eq_left hj, ite_eq_right hi, hex, hbase] at hv
        have := i.isLt
        omega
      · simp only [col, ite_eq_right hi, ite_eq_right hj, hbase] at hv
        exact Fin.ext hv
    let e : Fin k ↪ Fin n := ⟨col, hc⟩
    have hzero (j : Fin k) : M.submatrix id e r j = 0 := by
      change M r (col j) = 0
      by_cases hj : j = r
      · simpa only [col, ite_eq_left hj] using h
      · rw [show col j = base j from ite_eq_right hj, hsys, Matrix.one_apply_ne (Ne.symm hj)]
    exact hminor e (Matrix.det_eq_zero_of_row_eq_zero r hzero)
  let x : Fin k := ⟨0, by omega⟩
  let y : Fin k := ⟨1, by omega⟩
  have hxy : x ≠ y := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 1 at hv
    omega
  let ratio (a : Fin (n-k)) : F := M y (extra a) / M x (extra a)
  have hr (a : Fin (n-k)) : ratio a * M x (extra a) = M y (extra a) :=
    div_mul_cancel₀ _ (hnz x a)
  have hratio : Function.Injective ratio := by
    intro a b hab
    by_contra hne
    have havb : a.val ≠ b.val := fun h => hne (Fin.ext h)
    let col (j : Fin k) := if j = x then extra a else if j = y then extra b else base j
    have hcol (j : Fin k) :
        (j = x ∧ col j = extra a) ∨ (j = y ∧ col j = extra b) ∨ col j = base j := by
      by_cases hx : j = x
      · exact Or.inl ⟨hx, ite_eq_left hx⟩
      · by_cases hy : j = y
        · exact Or.inr (Or.inl ⟨hy, by simp only [col, ite_eq_right hx, ite_eq_left hy]⟩)
        · exact Or.inr (Or.inr (by simp only [col, ite_eq_right hx, ite_eq_right hy]))
    have hc : Function.Injective col := by
      intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      rcases hcol i with ⟨hi₀,hiC⟩ | ⟨hi₁,hiC⟩ | hiC <;>
        rcases hcol j with ⟨hj₀,hjC⟩ | ⟨hj₁,hjC⟩ | hjC
      all_goals first
        | exact hi₀.trans hj₀.symm
        | exact hi₁.trans hj₁.symm
        | rw [hiC,hjC] at hij
          have hv := congrArg Fin.val hij
          simp only [hex,hbase] at hv
          exact Fin.ext (by omega)
    let e : Fin k ↪ Fin n := ⟨col, hc⟩
    let T : Matrix (Fin k) (Fin k) F := M.submatrix id e
    have hre : T y = ratio a • T x := by
      funext i
      change M y (col i) = ratio a * M x (col i)
      by_cases hi : i = x
      · rw [show col i = extra a from ite_eq_left hi, hr]
      · by_cases hj : i = y
        · rw [show col i = extra b by simp only [col, ite_eq_right hi, ite_eq_left hj], hab, hr]
        · simp only [col, ite_eq_right hi, ite_eq_right hj, hsys,
            Matrix.one_apply_ne (Ne.symm hi), Matrix.one_apply_ne (Ne.symm hj), mul_zero]
    have hdet := Matrix.det_updateRow_add_smul_self T hxy.symm (-ratio a)
    have hvec : T y + (-ratio a) • T x = 0 := by rw [hre, neg_smul, add_neg_cancel]
    rw [hvec] at hdet
    have hz : (T.updateRow y 0).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero y (fun j => by simp only [Matrix.updateRow_self, Pi.zero_apply])
    exact hminor e (hdet.symm.trans hz)
  let ratios (a : Fin (n-k)) : Fˣ := Units.mk0 (ratio a) (div_ne_zero (hnz y a) (hnz x a))
  have hi : Function.Injective ratios := fun _ _ h => hratio (congrArg (fun u : Fˣ => (u : F)) h)
  have hcard := Fintype.card_le_of_injective ratios hi
  rw [Fintype.card_fin, Fintype.card_units] at hcard
  have hF : 0 < Fintype.card F := Fintype.card_pos
  calc
    n = (n - k) + k := (Nat.sub_add_cancel hkn).symm
    _ ≤ (Fintype.card F - 1) + k := Nat.add_le_add_right hcard k
    _ = _ := by omega

theorem target_bound : MdsOddFieldDimensionExcessCoeffBound (1) := by
  refine ⟨zero_le_one, ?_⟩
  intro F _ _ n k G _ hk _ hkn hG
  have hn := mdsLength F n k G hk hkn hG
  have hF : 1 ≤ Fintype.card F := Fintype.card_pos
  have hsum : n + 1 ≤ Fintype.card F + k := by omega
  have hreal : (n : ℝ) + 1 ≤ (Fintype.card F : ℝ) + (k : ℝ) := by exact_mod_cast hsum
  linarith only [hreal]

end SharpBounds

#print axioms SharpBounds.target_bound
