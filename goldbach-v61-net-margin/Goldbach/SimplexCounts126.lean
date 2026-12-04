import Init

namespace Goldbach.Audit5C
/-- Pairs (j,k) inside row i, stored without rectangular padding. -/
noncomputable def indices : List (Nat × Nat × Nat) :=
  (List.range 24).flatMap fun i =>
    (List.range ((93-i)/3 + 1 - i)).flatMap fun u =>
      let j := i+u
      (List.range ((93-i-j)/2 + 1 - j)).map fun v => (i,j,j+v)

theorem mem_indices (i j k : Nat) :
    (i,j,k) ∈ indices ↔ i ≤ j ∧ j ≤ k ∧ i+j+2*k ≤ 93 := by
  simp only [indices,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl, rfl, rfl⟩
    omega
  · rintro ⟨hij,hjk,h⟩
    refine ⟨i,by omega,j-i,by omega,k-j,by omega,rfl,by omega,by omega⟩

/-- The three counts select the three diagonal-volume formulas in Audit 5C. -/
noncomputable def classCounts : Nat × Nat × Nat :=
  indices.foldl (fun (d : Nat × Nat × Nat) (p : Nat × Nat × Nat) =>
    if p.1 = p.2.1 && p.2.1 = p.2.2 then (d.1,d.2.1,d.2.2+1)
    else if p.1 = p.2.1 || p.2.1 = p.2.2 then (d.1,d.2.1+1,d.2.2)
    else (d.1+1,d.2.1,d.2.2)) (0,0,0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem box_count : indices.length = 6528 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem class_counts : classCounts = (5584,920,24) := by decide +kernel

end Goldbach.Audit5C
