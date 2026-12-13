import CohenLenstraClassDag.Specs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

namespace CohenLenstraClassDag.HalfPlusEpsilonGaussCountEliminator

open Specs

theorem half_plus_gauss_forms_ok : HalfPlusEpsilonGaussCountEliminatorSpec := by
  classical
  intro hgauss ε hε d hd
  let s := Nat.sqrt (d / 3)
  let T := Finset.Icc 1 s ×ˢ Finset.Icc (-(s : ℤ)) (s : ℤ)
  let R := (Finset.Icc 1 d ×ˢ (Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc 1 d)).filter
    (fun abc => abc.2.1 ^ 2 - 4 * (abc.1 : ℤ) * (abc.2.2 : ℤ) = -(d : ℤ) ∧
      Int.gcd (Int.gcd (abc.1 : ℤ) abc.2.1) abc.2.2 = 1 ∧ |abc.2.1| ≤ (abc.1 : ℤ) ∧
      abc.1 ≤ abc.2.2)
  have hm {a c : ℕ} {b : ℤ} (h : (a, b, c) ∈ R) :=
    Finset.mem_filter.mp h
  have hR : R.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun (x : ℕ × ℤ × ℕ) => (x.1, x.2.1))
    · rintro ⟨a,b,c⟩ hx
      have h := hm hx
      have ha : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_product.mp h.1).1).1
      have hsq := hgauss d a c b h.2.1 h.2.2.2.1 h.2.2.2.2
      have has : a ≤ s := Nat.le_sqrt'.mpr (by omega)
      have hs' : (a : ℤ) ≤ (s : ℤ) := by exact_mod_cast has
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha, has⟩,
         Finset.mem_Icc.mpr (abs_le.mp (h.2.2.2.1.trans hs'))⟩
    · rintro ⟨a,b,c⟩ hx ⟨a',b',c'⟩ hy hab
      have ha : a = a' := congrArg Prod.fst hab
      have hb : b = b' := congrArg Prod.snd hab
      subst a'
      subst b'
      have h := hm hx
      have h' := hm hy
      have hap : 0 < a := (Finset.mem_Icc.mp (Finset.mem_product.mp h.1).1).1
      have haZ : (0 : ℤ) < a := by exact_mod_cast hap
      have hmul : (a : ℤ) * ((c : ℤ) - c') = 0 := by nlinarith only [h.2.1, h'.2.1]
      have hcast : (c : ℤ) = (c' : ℤ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left haZ.ne')
      have hc : c = c' := by exact_mod_cast hcast
      simp only [hc]
  have hT : T.card ≤ d := by
    have hstep : s ^ 2 ≤ d / 3 := Nat.sqrt_le' _
    have hs : 1 ≤ s := Nat.le_sqrt'.mpr (by omega)
    have his : (0 : ℤ) ≤ s := Int.natCast_nonneg _
    have hi : (Finset.Icc (-(s : ℤ)) (s : ℤ)).card = 2 * s + 1 := by
      have hi' := Int.card_Icc_of_le (a := -(s : ℤ)) (b := (s : ℤ)) (by omega)
      have hz : ((Finset.Icc (-(s : ℤ)) (s : ℤ)).card : ℤ) = ((2 * s + 1 : ℕ) : ℤ) := by
        push_cast
        omega
      exact_mod_cast hz
    simp only [T, Finset.card_product, Nat.card_Icc, add_tsub_cancel_right, hi]
    have hs3 : 3 * s ^ 2 ≤ d := by omega
    nlinarith only [hs3, Nat.le_mul_of_pos_left s hs]
  have hc : ((reducedPosDefFormsCount d : ℕ) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (show reducedPosDefFormsCount d ≤ d from hR.trans hT)
  rw [one_mul]
  have hbase : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hpow := Real.rpow_le_rpow_of_exponent_le hbase
    (show (1 : ℝ) ≤ 1 / 2 + ε by linarith only [hε])
  exact hc.trans (by simpa only [Real.rpow_one] using hpow)

#print axioms half_plus_gauss_forms_ok

end CohenLenstraClassDag.HalfPlusEpsilonGaussCountEliminator
