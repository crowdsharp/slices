import BrualdiRainbowTreesDag.Specs

namespace BrualdiRainbowTreesDag.TwoRainbowTreesAlwaysExistWitness

private theorem two_edges {n q : ℕ} (hn : 3 ≤ n)
    (col : Fin n → Fin n → Fin q)
    (symm : ∀ a b, col a b = col b a)
    (c : Fin q) (hmatch : ∀ u : Fin n, ∃ v, v ≠ u ∧ col u v = c) :
    ∃ x y : {e : Fin n × Fin n // e.1 < e.2},
      col x.val.1 x.val.2 = c ∧ col y.val.1 y.val.2 = c ∧ x ≠ y := by
  let u : Fin n := ⟨0, by omega⟩
  obtain ⟨v, hvu, hcv⟩ := hmatch u
  have huv : u < v := by
    change 0 < v.val
    have hnv : v.val ≠ 0 := fun h => hvu (Fin.ext h)
    omega
  let x : {e : Fin n × Fin n // e.1 < e.2} := ⟨(u,v), huv⟩
  let a : Fin n := ⟨1, by omega⟩
  let b : Fin n := ⟨2, by omega⟩
  have pick : ∃ w : Fin n, w ≠ u ∧ w ≠ v := by
    by_cases ha : a = v
    · exact ⟨b, by intro h; have := congrArg Fin.val h; contradiction,
        by intro h; have hh := congrArg Fin.val (h.trans ha.symm); change 2 = 1 at hh; omega⟩
    · exact ⟨a, by intro h; have := congrArg Fin.val h; contradiction, ha⟩
  obtain ⟨w, hwu, hwv⟩ := pick
  obtain ⟨z, hzw, hcz⟩ := hmatch w
  rcases lt_or_gt_of_ne hzw with hlt | hgt
  · let y : {e : Fin n × Fin n // e.1 < e.2} := ⟨(z,w), hlt⟩
    exact ⟨x, y, hcv, (symm z w).trans hcz, fun h => hwv (congrArg (fun e => e.val.2) h).symm⟩
  · let y : {e : Fin n × Fin n // e.1 < e.2} := ⟨(w,z), hgt⟩
    exact ⟨x, y, hcv, hcz, fun h => hwu (congrArg (fun e => e.val.1) h).symm⟩

theorem two_rainbow_trees_akbari_ok : Specs.TwoRainbowTreesAlwaysExistWitnessSpec := by
  classical
  intro m col hm hsym hmatch
  have two c := two_edges (by omega : 3 ≤ 2 * m) col hsym c (fun u => (hmatch u c).exists)
  choose x y hx hy hxy using two
  refine ⟨fun b c => if b = 0 then x c else y c, ?_, ?_⟩
  · intro b c
    by_cases h : b = 0
    · simpa [h] using hx c
    · simpa [h] using hy c
  · intro c
    simpa using hxy c

end BrualdiRainbowTreesDag.TwoRainbowTreesAlwaysExistWitness

#print axioms BrualdiRainbowTreesDag.TwoRainbowTreesAlwaysExistWitness.two_rainbow_trees_akbari_ok
