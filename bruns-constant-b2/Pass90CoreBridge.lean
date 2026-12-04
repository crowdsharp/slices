import Pass90Core
import Pass90Light

namespace TwinBrunSieve.Certificate90Light

private theorem core_product (fs : List ℕ) : Certificate90Core.product fs = fs.prod := by
  induction fs with
  | nil => rfl
  | cons a fs ih => simp only [Certificate90Core.product,List.prod_cons,ih]

private theorem core_flag (p : ℕ) : Certificate90Core.flag p = Certificate83.primeFlag p := by rfl
private theorem core_valid (q : ℕ) (fs : List ℕ) : Certificate90Core.valid q fs = valid q fs := by
  simp only [Certificate90Core.valid,valid,core_product,core_flag,Nat.Coprime]
private theorem core_units (q : ℕ) (fs : List ℕ) : Certificate90Core.units q fs = units q fs := by
  simp only [Certificate90Core.units,units,Certificate90Core.den,den,core_product,Nat.Coprime]
private theorem core_decode (q bits n : ℕ) : Certificate90Core.decode q bits n = decode q bits n := by
  induction n generalizing q bits with
  | zero => rfl
  | succ n ih => simp only [Certificate90Core.decode,decode,ih]
private theorem core_scan (lo n bits acc : ℕ) : Certificate90Core.scan lo n bits acc = scan lo n bits acc := by
  induction n generalizing bits acc with
  | zero => rfl
  | succ n ih =>
    simp only [Certificate90Core.scan,scan,Nat.Coprime,core_decode,core_valid,core_units,ih]

theorem core_evidence {lo n v : ℕ} (he : Certificate90Core.Evidence lo n v) : Evidence lo n v := by
  induction he with
  | leaf a n bits total h => exact .leaf a n bits total (by rwa [← core_scan])
  | join _ _ ih₁ ih₂ => exact .join ih₁ ih₂
end TwinBrunSieve.Certificate90Light
