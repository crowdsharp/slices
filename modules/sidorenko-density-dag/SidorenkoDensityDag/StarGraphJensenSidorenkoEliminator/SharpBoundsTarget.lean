import SidorenkoDensityDag.Specs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SidorenkoDensityDag.StarGraphJensenSidorenkoEliminator

private theorem sortedEdgesCard {v : ℕ} (H : SimpleGraph (Fin v)) (r : Fin v)
    (star : ∀ x y, H.Adj x y → x = r ∨ y = r) :
    let E := Finset.univ.filter (fun p : Fin v × Fin v => p.1.val < p.2.val ∧ H.Adj p.1 p.2)
    E.card = Fintype.card { t : Fin v // H.Adj r t } := by
  classical
  dsimp only
  let E := Finset.univ.filter (fun p : Fin v × Fin v => p.1.val < p.2.val ∧ H.Adj p.1 p.2)
  change E.card = Fintype.card {t : Fin v // H.Adj r t}
  have ordered (p : E) := (Finset.mem_filter.mp p.property).2
  let embed (t : {t : Fin v // H.Adj r t}) : E :=
    if h : r < t.val then
      ⟨(r,t.val), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, t.property⟩⟩
    else
      ⟨(t.val,r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change t.val.val < r.val
        have hn : r.val ≠ t.val.val := fun e => t.property.ne (Fin.ext e)
        have h' : ¬ r.val < t.val.val := h
        omega, t.property.symm⟩⟩
  let extract (p : E) : {t : Fin v // H.Adj r t} :=
    if h : p.val.1 = r then ⟨p.val.2, h ▸ (ordered p).2⟩
    else ⟨p.val.1, (star _ _ (ordered p).2).resolve_left h ▸ (ordered p).2.symm⟩
  let e : {t : Fin v // H.Adj r t} ≃ E :=
    { toFun := embed
      invFun := extract
      left_inv := by
        intro t
        have hn := t.property.ne
        by_cases hl : r < t.val
        · simp [embed, extract, hl]
        · simp [embed, extract, hl, Ne.symm hn]
      right_inv := by
        rintro ⟨⟨i,j⟩,h⟩
        obtain ⟨hi,hij⟩ := (Finset.mem_filter.mp h).2
        change i.val < j.val at hi
        change H.Adj i j at hij
        rcases star i j hij with e|e
        · subst i
          have hi' : r < j := hi
          simp [embed,extract,hi']
        · subst j
          have hnot : ¬ r < i := not_lt_of_ge (show i ≤ r from Nat.le_of_lt hi)
          simp [embed,extract,hij.ne,hnot] }
  rw [← Fintype.card_coe, Fintype.card_congr e]

private theorem vertexPartition {v : ℕ} (H : SimpleGraph (Fin v)) (r : Fin v) :
    v = 1 + Fintype.card {t : Fin v // H.Adj r t} +
      Fintype.card {t : Fin v // t ≠ r ∧ ¬ H.Adj r t} := by
  classical
  let X := { t : Fin v // H.Adj r t }
  let Z := { t : Fin v // t ≠ r ∧ ¬ H.Adj r t }
  let e : (Unit ⊕ X) ⊕ Z ≃ Fin v :=
    { toFun := fun s => match s with
        | .inl (.inl _) => r
        | .inl (.inr t) => t.val
        | .inr t => t.val
      invFun := fun t =>
        if he : t = r then .inl (.inl ())
        else if ha : H.Adj r t then .inl (.inr ⟨t,ha⟩)
        else .inr ⟨t,he,ha⟩
      left_inv := by
        rintro ((_ | x) | z)
        · simp
        · simp [Ne.symm x.property.ne,x.property]
        · simp [z.property.1,z.property.2]
      right_inv := by
        intro t
        by_cases he : t = r
        · simp [he]
        · by_cases ha : H.Adj r t <;> simp [he,ha] }
  simpa [Fintype.card_sum,X,Z] using (Fintype.card_congr e).symm

private theorem starCount {v n : ℕ} (H : SimpleGraph (Fin v)) (A : Fin n → Fin n → Bool)
    (r : Fin v) (star : ∀ x y, H.Adj x y → x = r ∨ y = r)
    (hsym : ∀ i j, A i j = A j i) :
    let d := Fintype.card {t : Fin v // H.Adj r t}
    let i := Fintype.card {t : Fin v // t ≠ r ∧ ¬ H.Adj r t}
    let D (u : Fin n) := Finset.univ.filter (fun w => A u w = true)
    Specs.homCount H A = (∑ u : Fin n, (D u).card ^ d) * n ^ i := by
  classical
  let X := {t : Fin v // H.Adj r t}
  let Z := {t : Fin v // t ≠ r ∧ ¬ H.Adj r t}
  let D (u : Fin n) := Finset.univ.filter (fun w => A u w = true)
  let F := Finset.univ.filter (fun f : Fin v → Fin n => ∀ i j, H.Adj i j → A (f i) (f j) = true)
  let P := Σ u : Fin n, (X → D u) × (Z → Fin n)
  change F.card = (∑ u : Fin n, (D u).card ^ Fintype.card X) * n ^ Fintype.card Z
  let recover (p : P) (t : Fin v) : Fin n :=
    if hr : t = r then p.1 else if hx : H.Adj r t then (p.2.1 ⟨t,hx⟩).val
      else p.2.2 ⟨t,hr,hx⟩
  have center (p : P) : recover p r = p.1 := by simp [recover]
  have leaf (p : P) (t : X) : recover p t.val = (p.2.1 t).val := by
    simp [recover, Ne.symm t.property.ne, t.property]
  have isolated (p : P) (t : Z) : recover p t.val = p.2.2 t := by
    simp [recover,t.property.1,t.property.2]
  have respects (p : P) (x y : Fin v) (h : H.Adj x y) :
      A (recover p x) (recover p y) = true := by
    rcases star x y h with hx|hy
    · subst x
      rw [center, leaf p ⟨y,h⟩]
      exact (Finset.mem_filter.mp (p.2.1 ⟨y,h⟩).property).2
    · subst y
      rw [center, leaf p ⟨x,h.symm⟩, hsym]
      exact (Finset.mem_filter.mp (p.2.1 ⟨x,h.symm⟩).property).2
  let pack (f : F) : P :=
    ⟨f.val r, (fun t => ⟨f.val t.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp f.property).2 _ _ t.property⟩⟩, fun t => f.val t.val)⟩
  have left (f : F) : recover (pack f) = f.val := by
    funext t
    by_cases ht : t = r
    · subst t
      rw [center]
    · by_cases hx : H.Adj r t
      · exact leaf (pack f) ⟨t,hx⟩
      · exact isolated (pack f) ⟨t,ht,hx⟩
  have hInj : Function.Injective recover := by
    rintro ⟨u,f,g⟩ ⟨w,f',g'⟩ h
    have hw : u = w :=
      (center ⟨u,f,g⟩).symm.trans ((congrFun h r).trans (center ⟨w,f',g'⟩))
    subst w
    have hf : f = f' := by
      funext t
      exact Subtype.ext ((leaf ⟨u,f,g⟩ t).symm.trans
        ((congrFun h t.val).trans (leaf ⟨u,f',g'⟩ t)))
    have hg : g = g' := by
      funext t
      exact (isolated ⟨u,f,g⟩ t).symm.trans
        ((congrFun h t.val).trans (isolated ⟨u,f',g'⟩ t))
    cases hf
    cases hg
    rfl
  let e : F ≃ P :=
    { toFun := pack
      invFun := fun p => ⟨recover p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, respects p⟩⟩
      left_inv := fun f => Subtype.ext (left f)
      right_inv := fun p => hInj (left ⟨recover p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, respects p⟩⟩) }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Finset.sum_mul]

private theorem pairCount {n : ℕ} (A : Fin n → Fin n → Bool) :
    (Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = true)).card =
      ∑ u : Fin n, (Finset.univ.filter (fun w => A u w = true)).card := by
  classical
  let D (u : Fin n) := Finset.univ.filter (fun w => A u w = true)
  let K := Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = true)
  let e : K ≃ Σ u : Fin n, D u :=
    { toFun := fun p => ⟨p.val.1, ⟨p.val.2, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp p.property).2⟩⟩⟩
      invFun := fun u => ⟨(u.1,u.2.val), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp u.2.property).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change K.card = ∑ u : Fin n, (D u).card
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_coe]
theorem star_jensen_sidorenko_ok : SidorenkoDensityDag.Specs.StarGraphJensenSidorenkoEliminatorSpec := by
  intro v n hn H A r hstar hsym
  classical
  let X := {t : Fin v // H.Adj r t}
  let Z := {t : Fin v // t ≠ r ∧ ¬ H.Adj r t}
  let D (u : Fin n) := Finset.univ.filter (fun w => A u w = true)
  let E := Finset.univ.filter (fun p : Fin v × Fin v => p.1.val < p.2.val ∧ H.Adj p.1 p.2)
  let K := Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = true)
  change ((K.card : ℝ) / (n : ℝ)^2)^E.card ≤ (Specs.homCount H A : ℝ) / (n : ℝ)^v
  have hE : E.card = Fintype.card X := sortedEdgesCard H r hstar
  have hv : v = 1 + Fintype.card X + Fintype.card Z := vertexPartition H r
  have hH : Specs.homCount H A = (∑ u : Fin n, (D u).card ^ Fintype.card X) *
      n ^ Fintype.card Z := starCount H A r hstar hsym
  have hK : K.card = ∑ u : Fin n, (D u).card := pairCount A
  have hnq : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rcases Nat.eq_zero_or_pos (Fintype.card X) with hz | hnX
  · rw [hE, hz, pow_zero, hH, hz]
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    change 1 ≤ ((n * n ^ Fintype.card Z : ℕ) : ℝ) / (n : ℝ)^v
    rw [← pow_succ', show Fintype.card Z + 1 = v by omega, Nat.cast_pow,
      div_self (pow_ne_zero _ hnq.ne')]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hnX.ne'
    have hJ : (∑ u : Fin n, ((D u).card : ℝ)) ^ (d+1) ≤
        (n : ℝ)^d * ∑ u : Fin n, ((D u).card : ℝ) ^ (d+1) := by
      simpa using (pow_sum_le_card_mul_sum_pow (s := Finset.univ)
        (f := fun u : Fin n => ((D u).card : ℝ)) (fun u _ => Nat.cast_nonneg _) d)
    rw [hE, hd, hK, hH, hd, Nat.cast_mul, Nat.cast_pow]
    simp only [Nat.cast_sum, Nat.cast_pow]
    rw [div_pow, ← pow_mul]
    apply (div_le_div_iff₀ (pow_pos hnq _) (pow_pos hnq _)).mpr
    have hs := mul_le_mul_of_nonneg_right hJ (pow_nonneg hnq.le v)
    apply hs.trans_eq
    let S : ℝ := ∑ u : Fin n, ((D u).card : ℝ) ^ (d+1)
    change ((n : ℝ)^d * S) * (n : ℝ)^v =
      (S * (n : ℝ)^Fintype.card Z) * (n : ℝ)^(2*(d+1))
    calc
      _ = S * (n : ℝ)^(d+v) := by rw [pow_add]; ring
      _ = S * (n : ℝ)^(Fintype.card Z + 2*(d+1)) := by
        rw [show d+v = Fintype.card Z + 2*(d+1) by omega]
      _ = _ := by rw [pow_add]; ring

end SidorenkoDensityDag.StarGraphJensenSidorenkoEliminator
