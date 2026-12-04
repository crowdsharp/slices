import Subcubic.BT210Support
import BrunTitchmarsh.Euler210Certificate
import BrunTitchmarsh.EulerProductCertificate

/-! Pass93 compatibility names for the native Brun–Titchmarsh proofs. -/
namespace Subcubic.Wheel210.BT
open Finset
noncomputable alias halfEulerFactor := BrunTitchmarsh.halfEulerFactor
theorem halfEulerFactor_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ halfEulerFactor n := by
  apply BrunTitchmarsh.halfEulerFactor_ge_one <;> assumption

abbrev EulerRow := BrunTitchmarsh.EulerRow
alias EulerRow.mk := BrunTitchmarsh.EulerRow.mk
abbrev EulerRow.prime (r : EulerRow) : ℕ := BrunTitchmarsh.EulerRow.prime r
abbrev EulerRow.rootLower (r : EulerRow) : ℕ := BrunTitchmarsh.EulerRow.rootLower r
abbrev EulerRow.factorUpper (r : EulerRow) : ℕ := BrunTitchmarsh.EulerRow.factorUpper r
abbrev EulerRow.Valid (S : ℕ) (r : EulerRow) : Prop := BrunTitchmarsh.EulerRow.Valid S r
theorem EulerRow.factor_bound {S : ℕ} (hS : 0 < S) {r : EulerRow} (hr : r.Valid S) :
    halfEulerFactor r.prime ≤ (r.factorUpper : ℝ) / S := by
  apply BrunTitchmarsh.EulerRow.factor_bound <;> assumption

noncomputable alias roundedEulerProduct := BrunTitchmarsh.roundedEulerProduct
theorem rounded_mul_le {S a b : ℕ} (hS : 0 < S) :
    (a : ℝ) / S * ((b : ℝ) / S) ≤ (((a * b + (S - 1)) / S : ℕ) : ℝ) / S := by
  apply BrunTitchmarsh.rounded_mul_le <;> assumption

theorem roundedEulerProduct_sound {S : ℕ} (hS : 0 < S) (rows : List EulerRow)
    (hv : ∀ r ∈ rows, r.Valid S) :
    (rows.map (fun r => halfEulerFactor r.prime)).prod ≤ (roundedEulerProduct S rows : ℝ) / S := by
  apply BrunTitchmarsh.roundedEulerProduct_sound <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset
noncomputable alias finitePrimeTest2100 := BrunTitchmarsh.finitePrimeTest2100
theorem prime_passes_test2100 {n : ℕ} (hn : n.Prime) : finitePrimeTest2100 n := by
  apply BrunTitchmarsh.prime_passes_test2100 <;> assumption

noncomputable alias euler210Rows := BrunTitchmarsh.euler210Rows
theorem euler210_rows_valid : ∀ r ∈ euler210Rows, r.Valid 1000000 := by
  apply BrunTitchmarsh.euler210_rows_valid <;> assumption

theorem euler210_rows_nodup : (euler210Rows.map EulerRow.prime).Nodup := by
  apply BrunTitchmarsh.euler210_rows_nodup <;> assumption

theorem euler210_rows_cover : ∀ n : Fin 2101,
    2 ≤ (n : ℕ) → (n : ℕ).Coprime 210 → finitePrimeTest2100 n →
      (n : ℕ) ∈ euler210Rows.map EulerRow.prime := by
  apply BrunTitchmarsh.euler210_rows_cover <;> assumption

theorem euler210_rounded_certificate : roundedEulerProduct 1000000 euler210Rows ≤ 1500000 := by
  apply BrunTitchmarsh.euler210_rounded_certificate <;> assumption

theorem euler210_product_le :
    (euler210Rows.map (fun r => halfEulerFactor r.prime)).prod ≤ (3 / 2 : ℝ) := by
  apply BrunTitchmarsh.euler210_product_le <;> assumption

end Subcubic.Wheel210.BT
