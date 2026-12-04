import Goldbach.InPlaceStepCheck

/-! Linear extraction checker, avoiding repeated array indexing in large
numerical prefix certificates. -/
set_option Elab.async false
open scoped BigOperators
namespace Goldbach
namespace InPlaceDP

theorem sum_read_eq_take (a : Buffer) {n : ℕ} (hn : n ≤ a.size) :
    (∑ b ∈ Finset.range n, read a b) = (a.toList.take n).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (by omega),List.sum_take_succ a.toList n (by simpa using (show n < a.size by omega))]
    congr 1
    simp [read,Array.getElem?_eq_getElem (show n < a.size by omega)]

theorem prefixSum_eq_take (a : Buffer) {b : ℕ} (hb : b < a.size) :
    prefixSum a b = (a.toList.take (b+1)).sum := sum_read_eq_take a (by omega)

theorem prefix_of_check (a : Buffer) (b : ℕ) (v : ℤ) (hb : b < a.size)
    (hc : ((a.toList.take (b+1)).sum == v) = true) : prefixSum a b = v := by
  rw [prefixSum_eq_take a hb]
  exact of_decide_eq_true hc

theorem initial_list (s : ℤ) (n : ℕ) : initial s (n+1) = (s::List.replicate n 0).toArray := by
  apply Array.toList_inj.mp
  simp only [initial,Array.toList_ofFn,List.toList_toArray,List.ofFn_succ]
  simp [List.ofFn_const]

theorem sweep_of_list_check (u : Bool) (f : LogDP.Factor) (xs ys : List ℤ)
    (hc : (ys == rowStep u f xs) = true) : sweep u f xs.toArray = ys.toArray := by
  apply sweep_eq_of_check
  simpa only [sweepCheck,List.toList_toArray] using hc

theorem prefix_of_list_check (xs : List ℤ) (b : ℕ) (v : ℤ) (hb : b < xs.length)
    (hc : ((xs.take (b+1)).sum == v) = true) : prefixSum xs.toArray b = v := by
  apply prefix_of_check _ _ _ (by simpa using hb)
  simpa only [List.toList_toArray] using hc

end InPlaceDP
end Goldbach
