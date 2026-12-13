import AlbertsonCrossingDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

open scoped Classical

namespace AlbertsonCrossingDag.ExactCompleteGraphFiveAndSixCrossingWitness

theorem complete_of_chromatic {r : ℕ} (adj : Fin r → Fin r → Bool)
    (hdiag : ∀ u, adj u u = false) (hsym : ∀ u v, adj u v = adj v u)
    (hcolor : ¬ ∃ col : Fin r → Fin (r - 1), ∀ u v, adj u v = true → col u ≠ col v)
    {a b : Fin r} (hne : a ≠ b) : adj a b = true := by
  by_contra hab
  have hf : adj a b = false := Bool.eq_false_iff.mpr hab
  have hcard : Fintype.card {w : Fin r // w ≠ a} = r - 1 := by
    rw [Fintype.card_subtype_compl]
    simp
  let en := Fintype.equivFinOfCardEq hcard
  let merge (u : Fin r) : {w : Fin r // w ≠ a} :=
    ⟨if u = a then b else u, by
      split_ifs with hu
      · exact hne.symm
      · exact hu⟩
  apply hcolor
  refine ⟨fun u => en (merge u), ?_⟩
  intro u v huv he
  have h := congrArg Subtype.val (en.injective he)
  change (if u = a then b else u) = (if v = a then b else v) at h
  split_ifs at h with hu hv
  · subst u v
    simp [hdiag] at huv
  · subst u v
    simp [hf] at huv
  · subst u v
    rw [hsym, hf] at huv
    contradiction
  · subst v
    simp [hdiag] at huv

variable {n : ℕ}

def area (pts : Fin n → Fin 2 → ℝ) (a b c : Fin n) : ℝ :=
  (pts b 0 - pts a 0) * (pts c 1 - pts a 1) -
    (pts b 1 - pts a 1) * (pts c 0 - pts a 0)

def Cross (pts : Fin n → Fin 2 → ℝ) (a b c d : Fin n) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
    ∀ k : Fin 2, (1 - s) * pts a k + s * pts b k = (1 - t) * pts c k + t * pts d k

private theorem cross_of_weights (pts : Fin n → Fin 2 → ℝ) (a b c d : Fin n)
    (A B C D : ℝ) (ha : 0 < A) (hb : 0 < B) (hc : C < 0) (hd : D < 0)
    (hs : A + B + C + D = 0)
    (hxy : ∀ k, A * pts a k + B * pts b k + C * pts c k + D * pts d k = 0) :
    Cross pts a b c d := by
  have hpos : 0 < A + B := add_pos ha hb
  refine ⟨B / (A + B), -D / (A + B), div_pos hb hpos, ?_,
    div_pos (neg_pos.mpr hd) hpos, ?_, ?_⟩
  · exact (div_lt_one hpos).2 (by linarith)
  · exact (div_lt_one hpos).2 (by linarith)
  · intro k
    have hden := hpos.ne'
    have hh := hxy k
    field_simp
    rw [show A + B - B = A by ring, show A + B - -D = -C by linarith]
    linear_combination hh

def quadProduct (pts : Fin n → Fin 2 → ℝ) (a b c d : Fin n) : ℝ :=
  area pts b c d * area pts a c d * area pts a b d * area pts a b c

set_option maxHeartbeats 400000 in
private theorem cross_of_balanced_product (pts : Fin n → Fin 2 → ℝ) (a b c d : Fin n)
    (A B C D : ℝ) (ha' : A ≠ 0) (hb' : B ≠ 0) (hc' : C ≠ 0) (hd' : D ≠ 0)
    (hsum : A + B + C + D = 0)
    (hxy : ∀ k, A * pts a k + B * pts b k + C * pts c k + D * pts d k = 0)
    (hp : 0 < A * B * C * D) :
    Cross pts a b c d ∨ Cross pts a c b d ∨ Cross pts a d b c := by
  simp only [mul_pos_iff, mul_neg_iff] at hp
  rcases lt_or_gt_of_ne ha' with ha₀ | ha₀ <;>
    rcases lt_or_gt_of_ne hb' with hb₀ | hb₀ <;>
    rcases lt_or_gt_of_ne hc' with hc₀ | hc₀ <;>
    rcases lt_or_gt_of_ne hd' with hd₀ | hd₀
  all_goals try exact False.elim ((add_pos (add_pos (add_pos ha₀ hb₀) hc₀) hd₀).ne' hsum)
  all_goals try exact False.elim ((add_neg (add_neg (add_neg ha₀ hb₀) hc₀) hd₀).ne hsum)
  all_goals try
    exfalso
    clear hxy hsum
    have haNot := lt_asymm ha₀
    have hbNot := lt_asymm hb₀
    have hcNot := lt_asymm hc₀
    have hdNot := lt_asymm hd₀
    tauto
  · left
    exact cross_of_weights pts a b c d (-A) (-B) (-C) (-D)
      (neg_pos.mpr ha₀) (neg_pos.mpr hb₀) (neg_lt_zero.mpr hc₀) (neg_lt_zero.mpr hd₀)
      (by linear_combination -hsum) (fun k => by linear_combination -(hxy k))
  · right; left
    exact cross_of_weights pts a c b d (-A) (-C) (-B) (-D)
      (neg_pos.mpr ha₀) (neg_pos.mpr hc₀) (neg_lt_zero.mpr hb₀) (neg_lt_zero.mpr hd₀)
      (by linear_combination -hsum) (fun k => by linear_combination -(hxy k))
  · right; right
    exact cross_of_weights pts a d b c (-A) (-D) (-B) (-C)
      (neg_pos.mpr ha₀) (neg_pos.mpr hd₀) (neg_lt_zero.mpr hb₀) (neg_lt_zero.mpr hc₀)
      (by linear_combination -hsum) (fun k => by linear_combination -(hxy k))
  · right; right
    exact cross_of_weights pts a d b c A D B C
      ha₀ hd₀ hb₀ hc₀ (by linear_combination hsum) (fun k => by linear_combination hxy k)
  · right; left
    exact cross_of_weights pts a c b d A C B D
      ha₀ hc₀ hb₀ hd₀ (by linear_combination hsum) (fun k => by linear_combination hxy k)
  · left
    exact cross_of_weights pts a b c d A B C D
      ha₀ hb₀ hc₀ hd₀ hsum hxy

theorem cross_of_positive_quadProduct (pts : Fin n → Fin 2 → ℝ) {a b c d : Fin n}
    (ha : area pts b c d ≠ 0) (hb : area pts a c d ≠ 0)
    (hc : area pts a b d ≠ 0) (hd : area pts a b c ≠ 0)
    (hprod : 0 < quadProduct pts a b c d) :
    Cross pts a b c d ∨ Cross pts a c b d ∨ Cross pts a d b c := by
  let A := area pts b c d
  let B := -area pts a c d
  let C := area pts a b d
  let D := -area pts a b c
  have ha' : A ≠ 0 := ha
  have hb' : B ≠ 0 := neg_ne_zero.mpr hb
  have hc' : C ≠ 0 := hc
  have hd' : D ≠ 0 := neg_ne_zero.mpr hd
  have hsum : A + B + C + D = 0 := by dsimp [A, B, C, D, area]; ring
  have hxy (k : Fin 2) : A * pts a k + B * pts b k + C * pts c k + D * pts d k = 0 := by
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl <;> dsimp [A, B, C, D, area] <;> ring
  have hp : 0 < A * B * C * D := by
    convert hprod using 1
    dsimp [A, B, C, D, quadProduct]
    ring
  exact cross_of_balanced_product pts a b c d A B C D ha' hb' hc' hd' hsum hxy hp

private abbrev EdgePair (n : ℕ) := (Fin n × Fin n) × (Fin n × Fin n)

private noncomputable def crossingPairs (adj : Fin n → Fin n → Bool) (pts : Fin n → Fin 2 → ℝ) :
    Finset (EdgePair n) :=
  Finset.univ.filter fun q =>
    q.1.1 < q.1.2 ∧ q.2.1 < q.2.2 ∧ q.1.1 < q.2.1 ∧
    q.1.1 ≠ q.2.2 ∧ q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
    adj q.1.1 q.1.2 = true ∧ adj q.2.1 q.2.2 = true ∧
    Cross pts q.1.1 q.1.2 q.2.1 q.2.2

private def endpoints (q : EdgePair n) : Finset (Fin n) :=
  {q.1.1, q.1.2, q.2.1, q.2.2}

private theorem crossing_pair {adj : Fin n → Fin n → Bool} {pts : Fin n → Fin 2 → ℝ}
    (hcomplete : ∀ {u v}, u ≠ v → adj u v = true)
    {U : Finset (Fin n)} {a b c d : Fin n}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U)
    (hab : a < b) (hcd : c < d) (hac : a < c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcross : Cross pts a b c d) :
    ∃ q ∈ crossingPairs adj pts, endpoints q ⊆ U := by
  refine ⟨((a, b), (c, d)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · exact ⟨hab, hcd, hac, had, hbc, hbd, hcomplete hab.ne, hcomplete hcd.ne, hcross⟩
  · simp [endpoints, Finset.insert_subset_iff, ha, hb, hc, hd]

private theorem area_ne_of_lt {pts : Fin n → Fin 2 → ℝ}
    (hgeneral : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c → area pts a b c ≠ 0)
    {a b c : Fin n} (hab : a < b) (hbc : b < c) : area pts a b c ≠ 0 :=
  hgeneral a b c hab.ne hbc.ne (hab.trans hbc).ne

private theorem quad_ne_of_lt {pts : Fin n → Fin 2 → ℝ}
    (hgeneral : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c → area pts a b c ≠ 0)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    quadProduct pts a b c d ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (area_ne_of_lt hgeneral hbc hcd)
    (area_ne_of_lt hgeneral (hab.trans hbc) hcd))
    (area_ne_of_lt hgeneral hab (hbc.trans hcd))) (area_ne_of_lt hgeneral hab hbc)

private theorem crossing_of_quad {adj : Fin n → Fin n → Bool} {pts : Fin n → Fin 2 → ℝ}
    (hcomplete : ∀ {u v}, u ≠ v → adj u v = true)
    (hgeneral : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c → area pts a b c ≠ 0)
    {U : Finset (Fin n)} {a b c d : Fin n}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hprod : 0 < quadProduct pts a b c d) :
    ∃ q ∈ crossingPairs adj pts, endpoints q ⊆ U := by
  obtain h₁ | h₂ | h₃ := cross_of_positive_quadProduct pts
    (area_ne_of_lt hgeneral hbc hcd) (area_ne_of_lt hgeneral (hab.trans hbc) hcd)
    (area_ne_of_lt hgeneral hab (hbc.trans hcd)) (area_ne_of_lt hgeneral hab hbc) hprod
  · exact crossing_pair hcomplete ha hb hc hd hab hcd (hab.trans hbc)
      (hab.trans (hbc.trans hcd)).ne hbc.ne (hbc.trans hcd).ne h₁
  · exact crossing_pair hcomplete ha hc hb hd (hab.trans hbc) (hbc.trans hcd) hab
      (hab.trans (hbc.trans hcd)).ne hbc.ne' hcd.ne h₂
  · exact crossing_pair hcomplete ha hd hb hc (hab.trans (hbc.trans hcd)) hbc hab
      (hab.trans hbc).ne (hbc.trans hcd).ne' hcd.ne' h₃

private theorem positive_quad_of_five {pts : Fin n → Fin 2 → ℝ}
    (hgeneral : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c → area pts a b c ≠ 0)
    {a b c d e : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    0 < quadProduct pts a b c d ∨ 0 < quadProduct pts a b c e ∨
      0 < quadProduct pts a b d e ∨ 0 < quadProduct pts a c d e ∨
      0 < quadProduct pts b c d e := by
  by_contra! h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  have hn₁ := lt_of_le_of_ne h₁ (quad_ne_of_lt hgeneral hab hbc hcd)
  have hn₂ := lt_of_le_of_ne h₂ (quad_ne_of_lt hgeneral hab hbc (hcd.trans hde))
  have hn₃ := lt_of_le_of_ne h₃ (quad_ne_of_lt hgeneral hab (hbc.trans hcd) hde)
  have hn₄ := lt_of_le_of_ne h₄ (quad_ne_of_lt hgeneral (hab.trans hbc) hcd hde)
  have hn₅ := lt_of_le_of_ne h₅ (quad_ne_of_lt hgeneral hbc hcd hde)
  have hnegative := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hn₁ hn₂) hn₃) hn₄) hn₅
  have hnonnegative : 0 ≤
      quadProduct pts a b c d * quadProduct pts a b c e * quadProduct pts a b d e *
        quadProduct pts a c d e * quadProduct pts b c d e := by
    calc
      0 ≤ (area pts a b c * area pts a b d * area pts a b e * area pts a c d *
          area pts a c e * area pts a d e * area pts b c d * area pts b c e *
          area pts b d e * area pts c d e) ^ 2 := sq_nonneg _
      _ = _ := by unfold quadProduct; ring
  exact hnonnegative.not_gt hnegative

private theorem crossing_of_five {adj : Fin n → Fin n → Bool} {pts : Fin n → Fin 2 → ℝ}
    (hcomplete : ∀ {u v}, u ≠ v → adj u v = true)
    (hgeneral : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c → area pts a b c ≠ 0)
    {U : Finset (Fin n)} (f : Fin 5 → Fin n)
    (hf : StrictMono f) (hU : ∀ i, f i ∈ U) :
    ∃ q ∈ crossingPairs adj pts, endpoints q ⊆ U := by
  have hab : f 0 < f 1 := hf (by decide)
  have hbc : f 1 < f 2 := hf (by decide)
  have hcd : f 2 < f 3 := hf (by decide)
  have hde : f 3 < f 4 := hf (by decide)
  rcases positive_quad_of_five hgeneral hab hbc hcd hde with h | h | h | h | h
  · exact crossing_of_quad hcomplete hgeneral (hU 0) (hU 1) (hU 2) (hU 3) hab hbc hcd h
  · exact crossing_of_quad hcomplete hgeneral (hU 0) (hU 1) (hU 2) (hU 4) hab hbc
      (hcd.trans hde) h
  · exact crossing_of_quad hcomplete hgeneral (hU 0) (hU 1) (hU 3) (hU 4) hab
      (hbc.trans hcd) hde h
  · exact crossing_of_quad hcomplete hgeneral (hU 0) (hU 2) (hU 3) (hU 4)
      (hab.trans hbc) hcd hde h
  · exact crossing_of_quad hcomplete hgeneral (hU 1) (hU 2) (hU 3) (hU 4) hbc hcd hde h

private theorem endpoint_count {adj : Fin n → Fin n → Bool} {pts : Fin n → Fin 2 → ℝ}
    {q : EdgePair n} (hq : q ∈ crossingPairs adj pts) : (endpoints q).card = 4 := by
  obtain ⟨hab, hcd, hac, had, hbc, hbd, _, _, _⟩ := (Finset.mem_filter.mp hq).2
  simp [endpoints, Finset.card_insert_of_notMem, hab.ne, hcd.ne, hac.ne, had, hbc, hbd]

theorem complete_six_three_crossings {adj : Fin 6 → Fin 6 → Bool} {pts : Fin 6 → Fin 2 → ℝ}
    (hcomplete : ∀ {u v}, u ≠ v → adj u v = true)
    (hgeneral : ∀ a b c : Fin 6, a ≠ b → b ≠ c → a ≠ c → area pts a b c ≠ 0) :
    3 ≤ Specs.straightLineCrossings 6 adj pts := by
  let S := crossingPairs adj pts
  let omitted (q : EdgePair 6) := Finset.univ \ endpoints q
  have hcover : S.biUnion omitted = Finset.univ := by
    ext i
    constructor
    · exact fun _ => Finset.mem_univ i
    · intro _
      obtain ⟨q, hq, hsub⟩ := crossing_of_five hcomplete hgeneral i.succAbove
        (Fin.strictMono_succAbove i)
        (fun j => Finset.mem_erase.mpr ⟨Fin.succAbove_ne i j, Finset.mem_univ _⟩)
      exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun hi => (Finset.mem_erase.mp (hsub hi)).1 rfl⟩⟩
  have hsum : (S.sum fun q => (omitted q).card) = S.card * 2 := by
    apply Finset.sum_const_nat
    intro q hq
    simp only [omitted, Finset.card_sdiff_of_subset (Finset.subset_univ _), endpoint_count hq,
      Finset.card_univ, Fintype.card_fin]
  have hcount : 6 ≤ S.card * 2 := by
    have h := Finset.card_biUnion_le (s := S) (t := omitted)
    rwa [hcover, Finset.card_univ, Fintype.card_fin, hsum] at h
  change 3 ≤ S.card
  omega

theorem complete_five_one_crossing {adj : Fin 5 → Fin 5 → Bool} {pts : Fin 5 → Fin 2 → ℝ}
    (hcomplete : ∀ {u v}, u ≠ v → adj u v = true)
    (hgeneral : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c → area pts a b c ≠ 0) :
    1 ≤ Specs.straightLineCrossings 5 adj pts := by
  rcases crossing_of_five hcomplete hgeneral (U := Finset.univ) id strictMono_id
    (fun _ => Finset.mem_univ _) with ⟨q, hq, _⟩
  exact Finset.card_pos.mpr ⟨q, hq⟩

theorem kr_56_guy_crossing_ok :
    Specs.ExactCompleteGraphFiveAndSixCrossingWitnessSpec := by
  intro r adj pts hr hr' hdiag hsym hcolor hgeneral
  have hcomplete {u v} (hne : u ≠ v) : adj u v = true :=
    complete_of_chromatic adj hdiag hsym hcolor hne
  have harea (a b c : Fin r) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
      area pts a b c ≠ 0 := sub_ne_zero.mpr (hgeneral a b c hab hbc hac)
  rcases (show r = 5 ∨ r = 6 by omega) with rfl | rfl
  · exact complete_five_one_crossing hcomplete harea
  · exact complete_six_three_crossings hcomplete harea

end AlbertsonCrossingDag.ExactCompleteGraphFiveAndSixCrossingWitness
