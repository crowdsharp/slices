import ChvatalSankoffLcsDag.Specs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace ChvatalSankoffLcsDag.SmallLengthsOneTwoThreeLcsShard

open ChvatalSankoffLcsDag.Specs

private def binaryWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => ((binaryWords n).map (true :: ·)) ++ ((binaryWords n).map (false :: ·))

private theorem sum_binaryWords {R : Type} [AddCommMonoid R] (n : ℕ) (F : List Bool → R) :
    (∑ u : Fin n → Bool, F (List.ofFn u)) = ((binaryWords n).map F).sum := by
  induction n generalizing F with
  | zero => simp [binaryWords, List.ofFn_zero, one_nsmul]
  | succ n ih =>
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) := Fin.consEquiv (fun _ => Bool)
    have he := Fintype.sum_equiv e
      (fun p => F (List.ofFn (e p))) (fun u => F (List.ofFn u)) (fun _ => rfl)
    rw [← he, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e, Fin.consEquiv_apply, List.ofFn_cons]
    rw [ih (fun xs => F (true :: xs)), ih (fun xs => F (false :: xs))]
    simp [binaryWords, List.map_map, Function.comp_def]

private noncomputable def lcsGrid (n : ℕ) : ℕ :=
  ((binaryWords n).map (fun u => ((binaryWords n).map (binLcsLen u)).sum)).sum

private theorem lcsGrid_eq_sum (n : ℕ) :
    (∑ u : Fin n → Bool, ∑ v : Fin n → Bool, binLcsLen (List.ofFn u) (List.ofFn v)) = lcsGrid n := by
  simp_rw [sum_binaryWords]
  exact sum_binaryWords n (fun u => ((binaryWords n).map (binLcsLen u)).sum)

private theorem grid1 : lcsGrid 1 = 2 := by
  norm_num [lcsGrid, binaryWords, binLcsLen]

private theorem grid2 : lcsGrid 2 = 18 := by
  norm_num [lcsGrid, binaryWords, binLcsLen]

private theorem grid3 : lcsGrid 3 = 116 := by
  norm_num [lcsGrid, binaryWords, binLcsLen]

theorem small_n123_lcs_sub082_ok : ChvatalSankoffLcsDag.Specs.SmallLengthsOneTwoThreeLcsShardSpec := by
  intro n h1 h3
  have h :
      (∑ u : Fin n → Bool, ∑ v : Fin n → Bool, (binLcsLen (List.ofFn u) (List.ofFn v) : ℝ)) =
        (lcsGrid n : ℝ) := by
    simpa only [Nat.cast_sum] using congrArg (fun z : ℕ => (z : ℝ)) (lcsGrid_eq_sum n)
  rw [h]
  have hn : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn with rfl | rfl | rfl
  · rw [grid1]
    norm_num
  · rw [grid2]
    norm_num
  · rw [grid3]
    norm_num

end ChvatalSankoffLcsDag.SmallLengthsOneTwoThreeLcsShard
