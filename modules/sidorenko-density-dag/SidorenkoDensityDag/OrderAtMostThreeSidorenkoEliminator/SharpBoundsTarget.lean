import SidorenkoDensityDag.Specs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SidorenkoDensityDag.OrderAtMostThreeSidorenkoEliminator

private theorem oneEdge : Specs.AtMostOneEdgeSidorenkoEliminatorSpec := by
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

private theorem wedgeCount {n : ℕ} (H : SimpleGraph (Fin 3)) (A : Fin n → Fin n → Bool)
    (hsym : ∀ i j, A i j = A j i) (c l r : Fin 3)
    (hcl : c ≠ l) (hcr : c ≠ r) (hlr : l ≠ r)
    (acl : H.Adj c l) (acr : H.Adj c r) (alr : ¬ H.Adj l r) :
    let k := (Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = true)).card
    k ^ 2 ≤ n * Specs.homCount H A := by
  classical
  let D (u : Fin n) := Finset.univ.filter (fun w => A u w = true)
  let K := Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = true)
  let F := Finset.univ.filter (fun f : Fin 3 → Fin n => ∀ i j, H.Adj i j → A (f i) (f j) = true)
  change K.card ^ 2 ≤ n * F.card
  have cover (i : Fin 3) : i = c ∨ i = l ∨ i = r := by
    exact (by decide : ∀ c l r i : Fin 3, c ≠ l → c ≠ r → l ≠ r →
      i = c ∨ i = l ∨ i = r) c l r i hcl hcr hlr
  have coverAdj (i j : Fin 3) (h : H.Adj i j) :
      (i = c ∧ (j = l ∨ j = r)) ∨ (j = c ∧ (i = l ∨ i = r)) := by
    have hn := h.ne
    have hn' : ¬ H.Adj r l := fun hs => alr hs.symm
    rcases cover i with hi | hi | hi <;> rcases cover j with hj | hj | hj <;>
      rw [hi,hj] at h hn ⊢ <;> simp_all
  have pairCard : K.card = ∑ u : Fin n, (D u).card := by
    let e : K ≃ Σ u : Fin n, D u :=
      { toFun := fun p => ⟨p.val.1, ⟨p.val.2, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp p.property).2⟩⟩⟩
        invFun := fun u => ⟨(u.1,u.2.val), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp u.2.property).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
    simp only [Fintype.card_coe]
  have tripleCard : F.card = ∑ u : Fin n, (D u).card ^ 2 := by
    let P := Σ u : Fin n, D u × D u
    let f (p : P) (i : Fin 3) : Fin n :=
      if i = c then p.1 else if i = l then p.2.1.val else p.2.2.val
    have fc (p : P) : f p c = p.1 := by simp [f]
    have fl (p : P) : f p l = p.2.1.val := by simp [f, Ne.symm hcl]
    have fr (p : P) : f p r = p.2.2.val := by simp [f, Ne.symm hcr, Ne.symm hlr]
    have respects (p : P) (i j : Fin 3) (h : H.Adj i j) : A (f p i) (f p j) = true := by
      have pl := (Finset.mem_filter.mp p.2.1.property).2
      have pr := (Finset.mem_filter.mp p.2.2.property).2
      rcases coverAdj i j h with ⟨hi,hj|hj⟩ | ⟨hj,hi|hi⟩
      · rw [hi,hj,fc,fl]; exact pl
      · rw [hi,hj,fc,fr]; exact pr
      · rw [hi,hj,fl,fc,hsym]; exact pl
      · rw [hi,hj,fr,fc,hsym]; exact pr
    let pack (g : F) : P :=
      ⟨g.val c,
        ⟨g.val l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp g.property).2 _ _ acl⟩⟩,
        ⟨g.val r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp g.property).2 _ _ acr⟩⟩⟩
    have left (g : F) : f (pack g) = g.val := by
      funext i
      rcases cover i with e|e|e
      · rw [e,fc]
      · rw [e,fl]
      · rw [e,fr]
    have hInj : Function.Injective f := by
      rintro ⟨u,x,y⟩ ⟨v,x',y'⟩ h
      have huv : u = v :=
        (fc ⟨u,x,y⟩).symm.trans ((congrFun h c).trans (fc ⟨v,x',y'⟩))
      subst v
      have hx : x = x' := Subtype.ext
        ((fl ⟨u,x,y⟩).symm.trans ((congrFun h l).trans (fl ⟨u,x',y'⟩)))
      have hy : y = y' := Subtype.ext
        ((fr ⟨u,x,y⟩).symm.trans ((congrFun h r).trans (fr ⟨u,x',y'⟩)))
      cases hx
      cases hy
      rfl
    let e : F ≃ P :=
      { toFun := pack
        invFun := fun p => ⟨f p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, respects p⟩⟩
        left_inv := fun g => Subtype.ext (left g)
        right_inv := fun p => hInj (left ⟨f p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, respects p⟩⟩) }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
    simp [pow_two]
  rw [pairCard, tripleCard]
  simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun u : Fin n => (D u).card))

private theorem wedgeOfTwoEdges (H : SimpleGraph (Fin 3)) (hb : Specs.isBipartiteSimple H)
    (p q : Fin 3 × Fin 3) (hpq : p ≠ q)
    (hpa : p.1.val < p.2.val ∧ H.Adj p.1 p.2) (hqa : q.1.val < q.2.val ∧ H.Adj q.1 q.2) :
    ∃ c l r : Fin 3, c ≠ l ∧ c ≠ r ∧ l ≠ r ∧ H.Adj c l ∧ H.Adj c r ∧ ¬ H.Adj l r := by
  obtain ⟨side,hs⟩ := hb
  have htri (a : H.Adj 0 1) (b : H.Adj 0 2) (c : H.Adj 1 2) : False := by
    have ea := hs 0 1 a
    have eb := hs 0 2 b
    have ec := hs 1 2 c
    cases h0 : side 0 <;> cases h1 : side 1 <;> cases h2 : side 2 <;> simp_all
  have classify (e : Fin 3 × Fin 3) (h : e.1.val < e.2.val) :
      e = (0,1) ∨ e = (0,2) ∨ e = (1,2) := by
    obtain ⟨i,j⟩ := e
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num
  rcases classify p hpa.1 with e|e|e <;> subst p <;>
    rcases classify q hqa.1 with e|e|e <;> subst q
  · exact (hpq rfl).elim
  · refine ⟨0, 1, 2, by decide, by decide, by decide, hpa.2, hqa.2, ?_⟩
    intro h
    exact htri hpa.2 hqa.2 h
  · refine ⟨1, 0, 2, by decide, by decide, by decide, hpa.2.symm, hqa.2, ?_⟩
    intro h
    exact htri hpa.2 h hqa.2
  · refine ⟨0, 2, 1, by decide, by decide, by decide, hpa.2, hqa.2, ?_⟩
    intro h
    exact htri hqa.2 hpa.2 h.symm
  · exact (hpq rfl).elim
  · refine ⟨2, 0, 1, by decide, by decide, by decide, hpa.2.symm, hqa.2.symm, ?_⟩
    intro h
    exact htri h hpa.2 hqa.2
  · refine ⟨1, 2, 0, by decide, by decide, by decide, hpa.2, hqa.2.symm, ?_⟩
    intro h
    exact htri hqa.2 h.symm hpa.2
  · refine ⟨2, 1, 0, by decide, by decide, by decide, hpa.2.symm, hqa.2.symm, ?_⟩
    intro h
    exact htri h.symm hqa.2 hpa.2
  · exact (hpq rfl).elim
theorem v_le3_sidorenko_ok : SidorenkoDensityDag.Specs.OrderAtMostThreeSidorenkoEliminatorSpec := by
  intro v n hn H A hv hb hsym
  classical
  let E := Finset.univ.filter (fun p : Fin v × Fin v => p.1.val < p.2.val ∧ H.Adj p.1 p.2)
  let K := Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = true)
  change ((K.card : ℝ) / (n : ℝ)^2)^E.card ≤
    (Specs.homCount H A : ℝ) / (n : ℝ)^v
  by_cases he1 : E.card ≤ 1
  · exact oneEdge hn H A hb hsym he1
  have huge := not_le.mp he1
  obtain ⟨p,hp,q,hq,hneq⟩ := Finset.one_lt_card.mp huge
  have hpa := (Finset.mem_filter.mp hp).2
  have hqa := (Finset.mem_filter.mp hq).2
  have hv3 : v = 3 := by
    by_contra hne
    rcases p with ⟨i,j⟩
    rcases q with ⟨u,w⟩
    refine hneq (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · change i.val = u.val
      have hi := i.isLt; have hj := j.isLt; have hu := u.isLt; have hw := w.isLt
      change i.val < j.val ∧ _ at hpa
      change u.val < w.val ∧ _ at hqa
      omega
    · change j.val = w.val
      have hi := i.isLt; have hj := j.isLt; have hu := u.isLt; have hw := w.isLt
      change i.val < j.val ∧ _ at hpa
      change u.val < w.val ∧ _ at hqa
      omega
  subst v
  obtain ⟨c,l,r,hcl,hcr,hlr,acl,acr,alr⟩ := wedgeOfTwoEdges H hb p q hneq hpa hqa
  have hep : E ⊆ ({(0,1),(0,2),(1,2)} : Finset (Fin 3 × Fin 3)) := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2.1
    obtain ⟨i,j⟩ := x
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num
  have he2 : E.card = 2 := by
    have hc : ({(0,1),(0,2),(1,2)} : Finset (Fin 3 × Fin 3)).card = 3 := by decide
    have hh := Finset.card_le_card hep
    rw [hc] at hh
    by_contra hne
    have heq : E = {(0,1),(0,2),(1,2)} :=
      Finset.eq_of_subset_of_card_le hep (by rw [hc]; omega)
    have h01 : H.Adj 0 1 := (Finset.mem_filter.mp (show (0,1) ∈ E by rw [heq]; decide)).2.2
    have h02 : H.Adj 0 2 := (Finset.mem_filter.mp (show (0,2) ∈ E by rw [heq]; decide)).2.2
    have h12 : H.Adj 1 2 := (Finset.mem_filter.mp (show (1,2) ∈ E by rw [heq]; decide)).2.2
    obtain ⟨side, hs⟩ := hb
    have ea := hs 0 1 h01
    have eb := hs 0 2 h02
    have ec := hs 1 2 h12
    cases h0 : side 0 <;> cases h1 : side 1 <;> cases h2 : side 2 <;> simp_all
  have hNat := wedgeCount H A hsym c l r hcl hcr hlr acl acr alr
  change K.card ^ 2 ≤ n * Specs.homCount H A at hNat
  have hh : (K.card : ℝ) ^ 2 ≤ (n : ℝ) * (Specs.homCount H A : ℝ) := by exact_mod_cast hNat
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [he2]
  rw [div_pow, ← pow_mul]
  norm_num
  apply (div_le_div_iff₀ (pow_pos hpos 4) (pow_pos hpos 3)).mpr
  have ht := mul_le_mul_of_nonneg_right hh (pow_nonneg hpos.le 3)
  convert ht using 1 <;> ring

end SidorenkoDensityDag.OrderAtMostThreeSidorenkoEliminator
