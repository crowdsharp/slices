import GracefulTreesDag.Specs

open scoped Classical

namespace GracefulTreesDag.RosaAlternatingPathGracefulWitness


theorem rosa_alternating_path_graceful_ok : GracefulTreesDag.Specs.RosaAlternatingPathGracefulWitnessSpec := by

  intro m adj hsym hpath
  let f (i : Fin (m+1)) : Fin (m+1) :=
    ⟨if i.val % 2 = 0 then i.val / 2 else m - i.val / 2, by
      have hi := i.isLt
      split <;> omega⟩
  let g (j : Fin (m+1)) : Fin (m+1) :=
    ⟨if j.val ≤ m/2 then 2*j.val else 2*(m-j.val)+1, by
      have hj := j.isLt
      split <;> omega⟩
  have hgf (i : Fin (m+1)) : g (f i) = i := by
    apply Fin.ext
    have hi := i.isLt
    dsimp only [g,f]
    split <;> (try split) <;> omega
  have hfg (j : Fin (m+1)) : f (g j) = j := by
    apply Fin.ext
    have hj := j.isLt
    dsimp only [g,f]
    split <;> (try split) <;> omega
  refine ⟨f, ⟨fun i j h => (hgf i).symm.trans ((congrArg g h).trans (hgf j)),
    fun j => ⟨g j, hfg j⟩⟩, ?_⟩
  intro d hd hdm
  let i := m-d
  have hi : i+1 < m+1 := by dsimp [i]; omega
  let a : Fin (m+1) := ⟨i,by omega⟩
  let b : Fin (m+1) := ⟨i+1,hi⟩
  have edge : adj a b = true := hpath i hi
  have hiSum : d + i = m := by dsimp [i]; omega
  by_cases h : i%2 = 0
  · refine ⟨a,b,edge,?_⟩
    change (if i%2=0 then i/2 else m-i/2)+d =
      if (i+1)%2=0 then (i+1)/2 else m-(i+1)/2
    split <;> (try split) <;> omega
  · refine ⟨b,a,(hsym b a).trans edge,?_⟩
    change (if (i+1)%2=0 then (i+1)/2 else m-(i+1)/2)+d =
      if i%2=0 then i/2 else m-i/2
    split <;> (try split) <;> omega


end GracefulTreesDag.RosaAlternatingPathGracefulWitness
