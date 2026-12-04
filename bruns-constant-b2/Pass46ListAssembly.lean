import Pass46BatchJoin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD

namespace TwinBrunSieve.Certificate46
open Certificate43 Certificate44 Certificate45

def defaultRow : Row := ⟨0,0,0,0,0⟩
def rowAt (rs : List Row) (k : ℕ) : Row := rs.getD k defaultRow

theorem rowAt_mem {rs : List Row} {k : ℕ} (hk : k < rs.length) : rowAt rs k ∈ rs := by
  rw [rowAt,List.getD_eq_getElem rs defaultRow hk]
  exact List.getElem_mem hk

theorem rowAt_index {rs : List Row} {n k : ℕ}
    (hkeys : rs.map Row.k = (List.range n).map (fun i : ℕ => (i : ℤ)+1)) (hk : k < n) :
    (rowAt rs k).k = (k : ℤ)+1 := by
  have hlen : rs.length = n := by simpa using congrArg List.length hkeys
  have hk' : k < rs.length := by omega
  have h := congrArg (fun l : List ℤ => l[k]?) hkeys
  rw [rowAt,List.getD_eq_getElem rs defaultRow hk']
  simpa only [List.getElem?_map,List.getElem?_eq_getElem hk',List.getElem?_range hk,
    Option.map,Option.some.injEq] using h

theorem sum_rowAt_upper (rs : List Row) :
    (∑ k ∈ Finset.range rs.length, (rowAt rs k).upperIntegral) =
      (rs.map Row.upperIntegral).sum := by
  rw [← Fin.sum_univ_eq_sum_range]
  convert Fin.sum_univ_fun_getElem rs Row.upperIntegral using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [rowAt,List.getD_eq_getElem rs defaultRow i.isLt]

end TwinBrunSieve.Certificate46
