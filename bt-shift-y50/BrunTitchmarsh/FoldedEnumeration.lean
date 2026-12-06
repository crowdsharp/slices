import BrunTitchmarsh.EnumerationRows

/-! Sum the verified traversal directly, avoiding the intermediate row list.
The equality theorem holds for any prime list and budget; arithmetic
correctness then follows from the earlier sorted-prime enumeration proof. -/
namespace BrunTitchmarsh

def foldSieveRows {α : Type*} [AddMonoid α] (W : ℕ) (ps : List ℕ) (f : SieveRow → α) : α :=
  match ps with
  | [] => if 1 ≤ W then f ⟨1, 1, 1⟩ else 0
  | p :: qs => if W < p then (if 1 ≤ W then f ⟨1, 1, 1⟩ else 0) else
      foldSieveRows W qs f + foldSieveRows (W / p) qs (fun r => f (SieveRow.extend p r))

theorem foldSieveRows_eq_sum {α : Type*} [AddMonoid α] (W : ℕ) (ps : List ℕ)
    (f : SieveRow → α) : foldSieveRows W ps f = ((enumerationRows W ps).map f).sum := by
  induction ps generalizing W f with
  | nil => simp [foldSieveRows, enumerationRows]; split_ifs <;> simp
  | cons p ps ih =>
    simp only [foldSieveRows, enumerationRows]
    split_ifs <;> simp [List.map_append, List.sum_append, List.map_map, ih, Function.comp_def]

def foldedSieveTotals (S W : ℕ) (ps : List ℕ) (phi psi : ℕ) : ℕ × ℕ :=
  match ps with
  | [] => if 1 ≤ W then (roundDown S 1 phi, roundUp S psi phi) else (0, 0)
  | p :: qs => if W < p then
      (if 1 ≤ W then (roundDown S 1 phi, roundUp S psi phi) else (0, 0)) else
      foldedSieveTotals S W qs phi psi +
        foldedSieveTotals S (W / p) qs (phi * (p - 1)) (psi * (p + 1))

theorem foldedSieveTotals_eq_fold (S W : ℕ) (ps : List ℕ) (phi psi : ℕ) :
    foldedSieveTotals S W ps phi psi = foldSieveRows W ps
      (fun r => (roundDown S 1 (phi * r.phi), roundUp S (psi * r.psi) (phi * r.phi))) := by
  induction ps generalizing W phi psi with
  | nil => by_cases h : 1 ≤ W <;> simp [foldedSieveTotals, foldSieveRows, h] <;> rfl
  | cons p ps ih =>
    simp only [foldedSieveTotals, foldSieveRows]
    split_ifs <;> simp [ih, SieveRow.extend, Nat.mul_assoc]

theorem sum_pair_rows (rs : List SieveRow) (f g : SieveRow → ℕ) :
    (rs.map (fun r => (f r, g r))).sum = ((rs.map f).sum, (rs.map g).sum) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [ih]

theorem foldedSieveTotals_eq_rowTotals (S W : ℕ) (ps : List ℕ) :
    foldedSieveTotals S W ps 1 1 = (rowJLower S W ps, rowUpsilonUpper S W ps) := by
  rw [foldedSieveTotals_eq_fold, foldSieveRows_eq_sum]
  simpa only [one_mul, rowJLower, rowUpsilonUpper] using
    sum_pair_rows (enumerationRows W ps) (fun r => roundDown S 1 r.phi)
      (fun r => roundUp S r.psi r.phi)

theorem foldedSieveTotals_eq_enumeration {ps : List ℕ}
    (hps : ∀ p ∈ ps, p.Prime) (hsort : ps.Pairwise (· < ·)) (S W : ℕ) :
    foldedSieveTotals S W ps 1 1 = (enumerationJLower S W ps, enumerationUpsilonUpper S W ps) := by
  rw [foldedSieveTotals_eq_rowTotals, rowJLower_eq hps hsort, rowUpsilonUpper_eq hps hsort]

end BrunTitchmarsh
