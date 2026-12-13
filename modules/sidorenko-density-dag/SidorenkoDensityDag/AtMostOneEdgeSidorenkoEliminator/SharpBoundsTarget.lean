import SidorenkoDensityDag.Specs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace SidorenkoDensityDag.AtMostOneEdgeSidorenkoEliminator


theorem at_most_one_edge_sidorenko_ok : SidorenkoDensityDag.Specs.AtMostOneEdgeSidorenkoEliminatorSpec := by
  intro v n hn H A _ hsym
  classical
  let E := Finset.univ.filter (fun p : Fin v × Fin v => p.1.val < p.2.val ∧ H.Adj p.1 p.2)
  let K := Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = true)
  change E.card ≤ 1 → ((K.card : ℝ) / (n : ℝ)^2)^E.card ≤
    (Specs.homCount H A : ℝ) / (n : ℝ)^v
  intro hE
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have memE (x y : Fin v) : (x,y) ∈ E ↔ x.val < y.val ∧ H.Adj x y := by simp [E]
  by_cases hz : E.card = 0
  · have hempty := Finset.card_eq_zero.mp hz
    have hnone (x y : Fin v) (hxy : H.Adj x y) : False := by
      rcases lt_trichotomy x.val y.val with hlt | heq | hgt
      · have hh := (memE x y).mpr ⟨hlt, hxy⟩
        simp [hempty] at hh
      · exact hxy.ne (Fin.ext heq)
      · have hh := (memE y x).mpr ⟨hgt, hxy.symm⟩
        simp [hempty] at hh
    have hcount : Specs.homCount H A = n^v := by
      unfold Specs.homCount
      rw [Finset.filter_true_of_mem (fun f _ x y hxy => (hnone x y hxy).elim)]
      simp
    rw [hz, pow_zero, hcount, Nat.cast_pow, div_self (pow_ne_zero _ hpos.ne')]
  · have hone : E.card = 1 := by omega
    obtain ⟨⟨x,y⟩, he⟩ := Finset.card_eq_one.mp hone
    have hm : (x,y) ∈ E := by rw [he]; simp
    have hxy := (memE x y).mp hm
    have hne : x ≠ y := fun h => hxy.1.ne (congrArg Fin.val h)
    have oriented (i j : Fin v) (hl : i.val < j.val) (ha : H.Adj i j) : (i,j) = (x,y) := by
      have hh := (memE i j).mpr ⟨hl, ha⟩
      rwa [he, Finset.mem_singleton] at hh
    have hhom (f : Fin v → Fin n) :
        (∀ i j, H.Adj i j → A (f i) (f j) = true) ↔ A (f x) (f y) = true := by
      refine ⟨fun h => h x y hxy.2, fun h i j ha => ?_⟩
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · have ⟨hi,hj⟩ := Prod.mk.inj (oriented i j hlt ha)
        simpa [hi,hj] using h
      · exact (ha.ne (Fin.ext heq)).elim
      · have ⟨hj,hi⟩ := Prod.mk.inj (oriented j i hgt ha.symm)
        simpa [hi,hj, hsym (f y) (f x)] using h
    let S : Finset (Fin v) := {x,y}
    have hS : S.card = 2 := by simp [S, hne]
    have hv : 2 ≤ v := by
      have hb := S.card_le_univ
      simpa [hS] using hb
    have hrest : Fintype.card {u : Fin v // u ∉ S} = v - 2 := by
      rw [Fintype.card_subtype_compl (fun u => u ∈ S), Fintype.card_coe, Fintype.card_fin, hS]
    have hCount : Specs.homCount H A = K.card * n^(v-2) := by
      unfold Specs.homCount
      have hfilter : (Finset.univ.filter (fun f : Fin v → Fin n =>
          ∀ i j, H.Adj i j → A (f i) (f j) = true)) =
          Finset.univ.filter (fun f => A (f x) (f y) = true) := by
        ext f
        simp [hhom f]
      rw [hfilter]
      let D := Finset.univ.filter (fun f : Fin v → Fin n => A (f x) (f y) = true)
      change D.card = _
      let recover (p : K × ({u : Fin v // u ∉ S} → Fin n)) (u : Fin v) : Fin n :=
        if hx : u = x then p.1.val.1 else if hy : u = y then p.1.val.2 else
          p.2 ⟨u, by simp [S, hx, hy]⟩
      have hxrec (p : K × ({u : Fin v // u ∉ S} → Fin n)) :
          recover p x = p.1.val.1 := by simp [recover]
      have hyrec (p : K × ({u : Fin v // u ∉ S} → Fin n)) :
          recover p y = p.1.val.2 := by simp [recover, Ne.symm hne]
      let split : D ≃ K × ({u : Fin v // u ∉ S} → Fin n) :=
        { toFun := fun f => (⟨(f.val x, f.val y),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp f.property).2⟩⟩,
            fun u => f.val u.val)
          invFun := fun p => ⟨recover p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hxrec, hyrec]
            exact (Finset.mem_filter.mp p.1.property).2⟩⟩
          left_inv := by
            intro f
            apply Subtype.ext
            funext u
            by_cases hu : u = x
            · subst u; simp [recover]
            · by_cases hu' : u = y
              · subst u; simp [recover, hu]
              · simp [recover, hu, hu']
          right_inv := by
            intro p
            apply Prod.ext
            · apply Subtype.ext
              exact Prod.ext (hxrec p) (hyrec p)
            · funext u
              have hu : u.val ≠ x ∧ u.val ≠ y := by simpa [S] using u.property
              simp [recover, hu.1, hu.2] }
      calc
        D.card = Fintype.card D := (Fintype.card_coe D).symm
        _ = Fintype.card (K × ({u : Fin v // u ∉ S} → Fin n)) := Fintype.card_congr split
        _ = _ := by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, hrest]
    have hp : (n : ℝ)^v = (n : ℝ)^2 * (n : ℝ)^(v-2) := by
      calc
        (n : ℝ)^v = (n : ℝ)^(2 + (v - 2)) := congrArg (fun t : ℕ => (n : ℝ)^t) (by omega)
        _ = _ := pow_add ..
    rw [hone, pow_one, hCount, Nat.cast_mul, Nat.cast_pow, hp]
    have hcancel : (K.card : ℝ) / (n : ℝ)^2 =
        ((K.card : ℝ) * (n : ℝ)^(v-2)) / ((n : ℝ)^2 * (n : ℝ)^(v-2)) := by
      field_simp [hpos.ne']
    exact le_of_eq hcancel

end SidorenkoDensityDag.AtMostOneEdgeSidorenkoEliminator
