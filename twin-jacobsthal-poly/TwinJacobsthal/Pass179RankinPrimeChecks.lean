import TwinJacobsthal.Pass179RankinPrimeBounds

namespace TwinJacobsthal.Pass179
open Pass170 Pass178
noncomputable section

def PrimeLogRowsChecked (blocks : List (Array RankinBox)) : Prop :=
  ∀ block ∈ blocks, ∀ k : ℕ, ∀ box : RankinBox, block[k]? = some box →
    ∃ lo hi : ℕ, checkPrimeLogBox box lo hi = true

theorem PrimeLogRowsChecked.append {xs ys : List (Array RankinBox)}
    (hx : PrimeLogRowsChecked xs) (hy : PrimeLogRowsChecked ys) :
    PrimeLogRowsChecked (xs++ys) := by
  intro block hblock k box hb
  rcases List.mem_append.mp hblock with h | h
  · exact hx block h k box hb
  · exact hy block h k box hb

theorem prime_log_block_checked (block : Array RankinBox) (data : Array (ℕ × ℕ))
    (hcheck : (List.range block.size).all (fun k =>
      match block[k]?, data[k]? with
      | some box, some (lo,hi) => checkPrimeLogBox box lo hi
      | _, _ => false) = true) : PrimeLogRowsChecked [block] := by
  intro b hb k box hk
  have he : b = block := by simpa only [List.mem_singleton] using hb
  subst b
  have hk' : k < block.size := (Array.getElem?_eq_some_iff.mp hk).1
  have h := List.all_eq_true.mp hcheck k (List.mem_range.mpr hk')
  rw [hk] at h
  cases hdata : data[k]? with
  | none => simp only [hdata] at h; contradiction
  | some p => exact ⟨p.1,p.2,by simpa only [hdata] using h⟩

end
end TwinJacobsthal.Pass179
