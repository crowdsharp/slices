import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharpNormGraph

private def qnorm {K : Type*} [Field K] (σ : K →+* K) (z : K) : K := z * σ z

private theorem qnorm_mul {K : Type*} [Field K] (σ : K →+* K) (x y : K) :
    qnorm σ (x*y) = qnorm σ x * qnorm σ y := by
  simp only [qnorm, map_mul]
  ring

private theorem qnorm_ne_zero {K : Type*} [Field K] (σ : K →+* K) {x : K} (hx : x ≠ 0) :
    qnorm σ x ≠ 0 := mul_ne_zero hx ((map_ne_zero σ).2 hx)

private theorem circle_intersection {K : Type*} [Field K] (σ : K →+* K)
    {c d z₀ z₁ z₂ : K} (hcd : c ≠ d)
    (h₁ : z₁ ≠ z₀) (h₂ : z₂ ≠ z₀)
    (hc₁ : qnorm σ (z₁ + c) = qnorm σ (z₀ + c))
    (hc₂ : qnorm σ (z₂ + c) = qnorm σ (z₀ + c))
    (hd₁ : qnorm σ (z₁ + d) = qnorm σ (z₀ + d))
    (hd₂ : qnorm σ (z₂ + d) = qnorm σ (z₀ + d)) : z₁ = z₂ := by
  let u := z₁ - z₀
  let v := z₂ - z₀
  let b := c - d
  have hu : u ≠ 0 := sub_ne_zero.mpr h₁
  have hv : v ≠ 0 := sub_ne_zero.mpr h₂
  have hb : b ≠ 0 := sub_ne_zero.mpr hcd
  have lin₁ : u * σ b + b * σ u = 0 := by
    simp only [qnorm, map_add] at hc₁ hd₁
    simp only [u, b, map_sub]
    linear_combination hc₁ - hd₁
  have lin₂ : v * σ b + b * σ v = 0 := by
    simp only [qnorm, map_add] at hc₂ hd₂
    simp only [v, b, map_sub]
    linear_combination hc₂ - hd₂
  have cross : v * σ u = u * σ v := by
    apply mul_left_cancel₀ hb
    linear_combination v * lin₁ - u * lin₂
  have quad₁ : u * σ u + u * σ (z₀ + c) + (z₀ + c) * σ u = 0 := by
    simp only [qnorm, map_add] at hc₁
    simp only [u, map_sub, map_add]
    linear_combination hc₁
  have quad₂ : v * σ v + v * σ (z₀ + c) + (z₀ + c) * σ v = 0 := by
    simp only [qnorm, map_add] at hc₂
    simp only [v, map_sub, map_add]
    linear_combination hc₂
  have hs : σ u = σ v := by
    apply mul_left_cancel₀ (mul_ne_zero hu hv)
    linear_combination v * quad₁ - u * quad₂ - (z₀ + c) * cross
  have hdif : u - v = 0 := by
    by_contra hn
    exact (map_ne_zero σ).2 hn (by rw [map_sub, hs, sub_self])
  have huv := sub_eq_zero.mp hdif
  exact sub_left_inj.mp huv

private theorem translated_circle {K : Type*} [Field K] (σ : K →+* K)
    {a c y α γ β : K} (hd : c ≠ a) (hα : α ≠ 0) (hβ : β ≠ 0)
    (ha : qnorm σ (y + a) = α*β) (hc : qnorm σ (y + c) = γ*β) :
    qnorm σ ((y + a)⁻¹ + (c-a)⁻¹) = γ / (α*qnorm σ (c-a)) := by
  have ha0 : y+a ≠ 0 := by
    intro h
    rw [h, qnorm, zero_mul] at ha
    exact mul_ne_zero hα hβ ha.symm
  have hd0 := sub_ne_zero.mpr hd
  have haux : ((y+a)⁻¹ + (c-a)⁻¹) * ((y+a)*(c-a)) = y+c := by
    field_simp
    ring
  have hm := congrArg (qnorm σ) haux
  rw [qnorm_mul, qnorm_mul, ha, hc] at hm
  apply (eq_div_iff (mul_ne_zero hα (qnorm_ne_zero σ hd0))).mpr
  apply mul_right_cancel₀ hβ
  linear_combination hm

/-- The norm-product adjacency relation never contains a complete 3 by 3 rectangle. -/
theorem no_norm_rectangle_three {K : Type*} [Field K] (σ : K →+* K)
    (L R : Fin 3 → K × K) (hL : Function.Injective L) (hR : Function.Injective R)
    (hα : ∀ i, (L i).2 ≠ 0) (hβ : ∀ j, (R j).2 ≠ 0)
    (h : ∀ i j, qnorm σ ((R j).1 + (L i).1) = (L i).2 * (R j).2) : False := by
  have firstL : Function.Injective (fun i => (L i).1) := by
    intro i j he
    apply hL
    refine Prod.ext he (mul_right_cancel₀ (hβ 0) ?_)
    change (L i).1 = (L j).1 at he
    rw [← h i 0, ← h j 0, he]
  have firstR : Function.Injective (fun i => (R i).1) := by
    intro i j he
    apply hR
    refine Prod.ext he (mul_left_cancel₀ (hα 0) ?_)
    change (R i).1 = (R j).1 at he
    rw [← h 0 i, ← h 0 j, he]
  let a := (L 0).1
  let b := (L 1).1
  let c := (L 2).1
  let z (j : Fin 3) := ((R j).1 + a)⁻¹
  have hzb : Function.Injective z := fun _ _ he =>
    firstR (add_right_cancel (inv_injective he))
  have hba : b ≠ a := fun e => (by decide : (1 : Fin 3) ≠ 0) (firstL e)
  have hca : c ≠ a := fun e => (by decide : (2 : Fin 3) ≠ 0) (firstL e)
  have hbc : (b-a)⁻¹ ≠ (c-a)⁻¹ := fun e =>
    have hd : b - a = c - a := inv_injective e
    have hh : b = c := sub_left_inj.mp hd
    (by decide : (1 : Fin 3) ≠ 2) (firstL hh)
  have hb (j) := translated_circle σ hba (hα 0) (hβ j) (h 0 j) (h 1 j)
  have hc (j) := translated_circle σ hca (hα 0) (hβ j) (h 0 j) (h 2 j)
  have hz₁ : z 1 ≠ z 0 := fun e => (by decide : (1 : Fin 3) ≠ 0) (hzb e)
  have hz₂ : z 2 ≠ z 0 := fun e => (by decide : (2 : Fin 3) ≠ 0) (hzb e)
  exact (by decide : (1 : Fin 3) ≠ 2) (hzb
    (circle_intersection σ hbc hz₁ hz₂ ((hb 1).trans (hb 0).symm) ((hb 2).trans (hb 0).symm)
      ((hc 1).trans (hc 0).symm) ((hc 2).trans (hc 0).symm)))

end CrowdSharpNormGraph





open scoped Classical

namespace CrowdSharpNormGraph

private abbrev Vertex (p : ℕ) [Fact p.Prime] := GaloisField p 2 × (ZMod p)ˣ

private def normRel (p : ℕ) [Fact p.Prime] (u v : Vertex p) : Prop :=
  Algebra.norm (ZMod p) (v.1 + u.1) = (u.2 : ZMod p) * (v.2 : ZMod p)

private theorem norm_formula (p : ℕ) [Fact p.Prime] (z : GaloisField p 2) :
    algebraMap (ZMod p) (GaloisField p 2) (Algebra.norm (ZMod p) z) =
      qnorm (frobenius (GaloisField p 2) p) z := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow,
    GaloisField.finrank p (by decide : 2 ≠ 0), Nat.card_zmod]
  simp [qnorm, frobenius_def, Finset.prod_range_succ]

private theorem norm_rectangle_free (p : ℕ) [Fact p.Prime] (L R : Fin 3 ↪ Vertex p)
    (h : ∀ i j, normRel p (L i) (R j)) : False := by
  let φ := algebraMap (ZMod p) (GaloisField p 2)
  let emb (u : Vertex p) : GaloisField p 2 × GaloisField p 2 := (u.1, φ u.2)
  have he : Function.Injective emb := by
    intro u v h
    have hfst := congrArg (fun z : GaloisField p 2 × GaloisField p 2 => z.1) h
    refine Prod.ext hfst (Units.ext ?_)
    exact (FaithfulSMul.algebraMap_injective _ _) (congrArg Prod.snd h)
  refine no_norm_rectangle_three (frobenius (GaloisField p 2) p) (emb ∘ L) (emb ∘ R)
    (he.comp L.injective) (he.comp R.injective) (fun i => (map_ne_zero φ).2 (L i).2.ne_zero)
      (fun j => (map_ne_zero φ).2 (R j).2.ne_zero) ?_
  intro i j
  have h' := congrArg φ (h i j)
  change φ (Algebra.norm (ZMod p) ((R j).1 + (L i).1)) =
    φ ((L i).2.val * (R j).2.val) at h'
  change (algebraMap (ZMod p) (GaloisField p 2)) (Algebra.norm (ZMod p) ((R j).1 + (L i).1)) = _ at h'
  rw [norm_formula, map_mul] at h'
  exact h'

private noncomputable def rightVertex (p : ℕ) [Fact p.Prime] (u : Vertex p)
    (y : {y : GaloisField p 2 // y ≠ -u.1}) : Vertex p :=
  (y.1, Units.mk0 ((u.2 : ZMod p)⁻¹ * Algebra.norm (ZMod p) (y.1 + u.1))
    (mul_ne_zero (inv_ne_zero u.2.ne_zero)
      (by
        intro h
        have hy : y.1 + u.1 ≠ 0 := fun hz => y.2 (eq_neg_of_add_eq_zero_left hz)
        have hh := congrArg (algebraMap (ZMod p) (GaloisField p 2)) h
        rw [map_zero, norm_formula] at hh
        exact qnorm_ne_zero _ hy hh)))

private theorem norm_degree (p : ℕ) [Fact p.Prime] [Fintype (GaloisField p 2)] (u : Vertex p) :
    ((Finset.univ : Finset (Vertex p)).filter (normRel p u)).card = p ^ 2 - 1 := by
  classical
  let S := (Finset.univ : Finset (Vertex p)).filter (normRel p u)
  let T := (Finset.univ : Finset (GaloisField p 2)).erase (-u.1)
  have hnonzero (v : ↥S) : v.val.1 ≠ -u.1 := by
    have hv := (Finset.mem_filter.mp v.property).2
    intro h
    change Algebra.norm (ZMod p) (v.val.1 + u.1) = _ at hv
    rw [h, neg_add_cancel, Algebra.norm_zero] at hv
    exact mul_ne_zero u.2.ne_zero v.val.2.ne_zero hv.symm
  let g (y : ↥T) := rightVertex p u ⟨y.val, (Finset.mem_erase.mp y.property).1⟩
  let equiv : ↥S ≃ ↥T :=
    { toFun := fun v => ⟨v.val.1, Finset.mem_erase.mpr ⟨hnonzero v, Finset.mem_univ _⟩⟩
      invFun := fun y => ⟨g y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change Algebra.norm (ZMod p) (y.val + u.1) =
          (u.2 : ZMod p) * ((u.2 : ZMod p)⁻¹ * Algebra.norm (ZMod p) (y.val + u.1))
        rw [← mul_assoc, mul_inv_cancel₀ u.2.ne_zero, one_mul]⟩⟩
      left_inv := fun v => Subtype.ext (Prod.ext rfl (Units.ext (by
        have hv := (Finset.mem_filter.mp v.property).2
        change (u.2 : ZMod p)⁻¹ * Algebra.norm (ZMod p) (v.val.1 + u.1) = (v.val.2 : ZMod p)
        rw [show Algebra.norm (ZMod p) (v.val.1 + u.1) = (u.2 : ZMod p) * v.val.2 from hv,
          ← mul_assoc, inv_mul_cancel₀ u.2.ne_zero, one_mul])))
      right_inv := fun _ => Subtype.ext rfl }
  change S.card = _
  rw [← Fintype.card_coe S, Fintype.card_congr equiv, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card, GaloisField.card p 2 (by decide)]
  
private theorem vertex_count (p : ℕ) [Fact p.Prime] [Fintype (GaloisField p 2)] :
    Fintype.card (Vertex p) = p^2 * (p-1) := by
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card (α := GaloisField p 2),
    GaloisField.card p 2 (by decide), ZMod.card_units]

private theorem norm_edges (p : ℕ) [Fact p.Prime] [Fintype (GaloisField p 2)] :
    ((Finset.univ : Finset (Vertex p × Vertex p)).filter (fun x => normRel p x.1 x.2)).card =
      Fintype.card (Vertex p) * (p ^ 2 - 1) := by
  classical
  let columns (u : Vertex p) := (Finset.univ : Finset (Vertex p)).filter (normRel p u)
  let S := (Finset.univ : Finset (Vertex p)).sigma columns
  let e : (Σ _ : Vertex p, Vertex p) ≃ Vertex p × Vertex p :=
    { toFun := fun z => (z.1,z.2), invFun := fun z => ⟨z.1,z.2⟩
      left_inv := fun ⟨_,_⟩ => rfl, right_inv := fun ⟨_,_⟩ => rfl }
  have hmap : S.map e.toEmbedding =
      ((Finset.univ : Finset (Vertex p × Vertex p)).filter (fun x => normRel p x.1 x.2)) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_map_equiv]
    simp [S, columns, e]
  rw [← hmap, Finset.card_map, show S = Finset.univ.sigma columns from rfl, Finset.card_sigma]
  have hcolumn (u : Vertex p) : (columns u).card = p ^ 2 - 1 := norm_degree p u
  simp [hcolumn]

end CrowdSharpNormGraph

open scoped Classical

namespace CrowdSharpNormGraph

private theorem three_into_four {V : Type*} (s : Finset V) (h : s.card = 4) :
    ∃ e : Fin 3 ↪ V, ∀ i, e i ∈ s := by
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans h)
  let f : Fin 3 → ↥s := fun i => e.symm (Fin.castLE (by decide : 3 ≤ 4) i)
  have hf : Function.Injective f := fun _ _ h =>
    Fin.ext (congrArg (fun i : Fin 4 => i.val) (e.symm.injective h))
  exact ⟨⟨fun i => (f i).val, fun _ _ h => hf (Subtype.ext h)⟩, fun i => (f i).property⟩

/-- Partition a square matrix into n-by-n cells, padding the last block of each coordinate. -/
private theorem dense_cell {V : Type*} [Fintype V] (adj : V → V → Prop)
    (avoid : ∀ L R : Fin 3 ↪ V, (∀ i j, adj (L i) (R j)) → False)
    (n : ℕ) (hn : 0 < n) :
    ∃ M : Fin n → Fin n → Bool,
      (¬ ∃ A B : Finset (Fin n), A.card = 4 ∧ B.card = 4 ∧
        ∀ u ∈ A, ∀ v ∈ B, M u v = true) ∧
      ((Finset.univ : Finset (V × V)).filter (fun p => adj p.1 p.2)).card ≤
        (Fintype.card V / n + 1) ^ 2 *
          ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => M p.1 p.2 = true)).card := by
  classical
  let m := Fintype.card V
  let r := m / n + 1
  have hpad : m ≤ r * n := by
    have hmod := Nat.mod_lt m hn
    have he := Nat.mod_add_div m n
    dsimp [r]
    rw [add_mul, one_mul, Nat.mul_comm (m/n) n]
    omega
  let e := Fintype.equivFin V
  let lift (x : V) : Fin r × Fin n := finProdFinEquiv.symm (Fin.castLE hpad (e x))
  have hlift : Function.Injective lift := fun _ _ h =>
    e.injective (Fin.ext (congrArg (fun i : Fin (r*n) => i.val) (finProdFinEquiv.symm.injective h)))
  let cell (b : Fin r × Fin r) (z : Fin n × Fin n) : Prop :=
    ∃ x y : V, lift x = (b.1,z.1) ∧ lift y = (b.2,z.2) ∧ adj x y
  let cells (b : Fin r × Fin r) := (Finset.univ : Finset (Fin n × Fin n)).filter (cell b)
  let W := (Finset.univ : Finset (Fin r × Fin r)).sigma cells
  let U := (Finset.univ : Finset (V × V)).filter (fun p => adj p.1 p.2)
  have hcount : U.card ≤ W.card := by
    let enc (p : V × V) : Σ _ : Fin r × Fin r, Fin n × Fin n :=
      ⟨((lift p.1).1,(lift p.2).1),((lift p.1).2,(lift p.2).2)⟩
    apply Finset.card_le_card_of_injOn enc
    · intro p hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, p.1, p.2, rfl, rfl, (Finset.mem_filter.mp hp).2⟩⟩
    · intro x _ y _ h
      have h1 := congrArg (fun p : Σ _ : Fin r × Fin r, Fin n × Fin n => p.1.1) h
      have h2 := congrArg (fun p : Σ _ : Fin r × Fin r, Fin n × Fin n => p.2.1) h
      have h3 := congrArg (fun p : Σ _ : Fin r × Fin r, Fin n × Fin n => p.1.2) h
      have h4 := congrArg (fun p : Σ _ : Fin r × Fin r, Fin n × Fin n => p.2.2) h
      exact Prod.ext (hlift (Prod.ext h1 h2)) (hlift (Prod.ext h3 h4))
  let zer : Fin r := ⟨0, Nat.succ_pos _⟩
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin r × Fin r)) (fun a => (cells a).card)
    ⟨(zer,zer), Finset.mem_univ _⟩
  have hc : W.card ≤ r^2 * (cells b).card := by
    rw [show W = Finset.univ.sigma cells from rfl, Finset.card_sigma]
    calc
      _ ≤ ∑ _a : Fin r × Fin r, (cells b).card := Finset.sum_le_sum hb
      _ = _ := by simp [Finset.sum_const, Fintype.card_prod, pow_two]
  let M (u v : Fin n) : Bool := decide (cell b (u,v))
  have hcard : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => M p.1 p.2 = true)) =
      cells b := by
    ext p
    simp [M, cells]
  refine ⟨M, ?_, by rw [hcard]; exact hcount.trans hc⟩
  rintro ⟨A,B,hA,hB,hAB⟩
  obtain ⟨i, hi⟩ := three_into_four A hA
  obtain ⟨j, hj⟩ := three_into_four B hB
  have hv (u v : Fin 3) : cell b (i u,j v) := of_decide_eq_true (hAB (i u) (hi u) (j v) (hj v))
  have hx (u : Fin 3) : ∃ x, lift x = (b.1,i u) := by
    obtain ⟨x, _, h, _, _⟩ := hv u 0
    exact ⟨x,h⟩
  have hy (v : Fin 3) : ∃ y, lift y = (b.2,j v) := by
    obtain ⟨_, y, _, h, _⟩ := hv 0 v
    exact ⟨y,h⟩
  choose x hx using hx
  choose y hy using hy
  have hxi : Function.Injective x := by
    intro u v he
    apply i.injective
    exact congrArg Prod.snd ((hx u).symm.trans ((congrArg lift he).trans (hx v)))
  have hyi : Function.Injective y := by
    intro u v he
    apply j.injective
    exact congrArg Prod.snd ((hy u).symm.trans ((congrArg lift he).trans (hy v)))
  apply avoid ⟨x,hxi⟩ ⟨y,hyi⟩
  intro u v
  obtain ⟨x', y', hx', hy', ha⟩ := hv u v
  have ex := hlift ((hx u).trans hx'.symm)
  have ey := hlift ((hy v).trans hy'.symm)
  simpa only [Function.Embedding.coeFn_mk, ex, ey] using ha

end CrowdSharpNormGraph

open scoped Classical

namespace CrowdSharpNormGraph

private theorem prime_cube_size (n : ℕ) (hn : 4 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ≤ p^2*(p-1) ∧
      (p : ℝ) ≤ 4 * ((n : ℝ) ^ (1/3 : ℝ)) := by
  let x := (n : ℝ) ^ (1/3 : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hx1 : 1 ≤ x := Real.one_le_rpow hn1 (by norm_num)
  have hx3 : x^3 = (n : ℝ) := by
    change ((n : ℝ) ^ (1/3 : ℝ)) ^ (3 : ℕ) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  let a := ⌊x⌋₊ + 1
  obtain ⟨p,hpprime,hap,hpa⟩ := Nat.exists_prime_lt_and_le_two_mul a (by dsimp [a]; omega)
  have hxlt : x < (a : ℝ) := by simpa [a] using Nat.lt_floor_add_one x
  have haub : (a : ℝ) ≤ x + 1 := by
    dsimp [a]
    push_cast
    exact add_le_add_left (Nat.floor_le (by linarith : 0 ≤ x)) _
  have hxpred : x ≤ ((p-1:ℕ) : ℝ) := hxlt.le.trans (by exact_mod_cast (show a ≤ p-1 by omega))
  have hxp : x ≤ (p : ℝ) := hxlt.le.trans (by exact_mod_cast hap.le)
  have hpupper : (p : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hpa
  refine ⟨p,hpprime,?_,by linarith only [hpupper,haub,hx1]⟩
  have hpower := mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ x) hxp 2) hxpred
    (by linarith) (sq_nonneg (p : ℝ))
  have hlhs : x^2*x = (n : ℝ) := by calc
    _ = x^3 := by ring
    _ = _ := hx3
  rw [hlhs] at hpower
  exact_mod_cast hpower

private theorem finite_density_arithmetic (n p v e : ℕ)
    (hn : 4 ≤ n) (hp : 2 ≤ p) (hv : v = p^2*(p-1)) (hvn : n ≤ v)
    (hpu : (p : ℝ) ≤ 4 * ((n : ℝ) ^ (1/3 : ℝ)))
    (hcount : v*(p^2-1) ≤ (v/n+1)^2*e) :
    (1 / 16 : ℝ) * ((n : ℝ) ^ (5/3 : ℝ)) ≤ (e : ℝ) := by
  have hpn : (1 : ℕ) ≤ p^2 := by
    nlinarith only [hp, Nat.zero_le (p^2)]
  have hp1 : (1 : ℕ) ≤ p := by omega
  have hvEq : (v : ℝ) = (p : ℝ)^2*((p : ℝ)-1) := by
    rw [hv]
    push_cast [Nat.cast_sub hp1]
    rfl
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hV : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hVn : (n : ℝ) ≤ v := by exact_mod_cast hvn
  have hdiv : ((v/n : ℕ) : ℝ) ≤ (v : ℝ) / n := by
    apply (le_div_iff₀ hN).mpr
    exact_mod_cast (Nat.div_mul_le_self v n)
  have hR : ((v/n+1 : ℕ) : ℝ) ≤ 2 * (v : ℝ) / n := by
    push_cast
    have hone : (1 : ℝ) ≤ (v : ℝ) / n := (le_div_iff₀ hN).mpr (by simpa using hVn)
    rw [mul_div_assoc]
    linarith only [hdiv,hone]
  have hcast := (Nat.cast_le (α := ℝ)).mpr hcount
  push_cast [Nat.cast_sub hpn] at hcast
  have hcast' : (v : ℝ)*((p : ℝ)^2-1) ≤ (2*(v : ℝ)/n)^2 * (e : ℝ) :=
    hcast.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by simpa using hR) 2) (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hcast' (sq_nonneg (n : ℝ))
  have hid : (n : ℝ)^2 * ((2*(v : ℝ)/n)^2*(e : ℝ)) = 4*(v : ℝ)^2*(e : ℝ) := by
    field_simp
    ring
  rw [hid] at hmul
  have hequiv : ((p : ℝ)^2 - 1) * (n : ℝ)^2 ≤ 4 * (v : ℝ) * e := by
    apply le_of_mul_le_mul_left ?_ hV
    convert hmul using 1 <;> ring
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hp1r : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hvp : (v : ℝ) ≤ (p : ℝ)*((p : ℝ)^2-1) := by
    rw [hvEq]
    nlinarith only [mul_nonneg hp0 (sub_nonneg.mpr hp1r)]
  have hsimple : (n : ℝ)^2 ≤ 4 * (p : ℝ) * e := by
    apply le_of_mul_le_mul_left ?_ hV
    calc
      _ ≤ ((p : ℝ)*((p : ℝ)^2-1))*(n : ℝ)^2 := mul_le_mul_of_nonneg_right hvp (sq_nonneg _)
      _ = (p : ℝ)*(((p : ℝ)^2-1)*(n : ℝ)^2) := by ring
      _ ≤ (p : ℝ)*(4*(v : ℝ)*e) := mul_le_mul_of_nonneg_left hequiv hp0
      _ = _ := by ring
  let x := (n : ℝ) ^ (1/3 : ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos hN _
  have hsplit : ((n : ℝ) ^ (5/3 : ℝ))*x = (n : ℝ)^2 := by
    rw [show x = (n : ℝ) ^ (1/3 : ℝ) from rfl, ← Real.rpow_add hN]
    norm_num [Real.rpow_two]
  have hlast : (n : ℝ)^2 ≤ 16*x*e := by
    calc
      _ ≤ 4*(p : ℝ)*e := hsimple
      _ = (p : ℝ)*(4*e) := by ring
      _ ≤ (4*x)*(4*e) := mul_le_mul_of_nonneg_right hpu (by positivity)
      _ = _ := by ring
  rw [← hsplit] at hlast
  have hf : (n : ℝ) ^ (5/3 : ℝ) ≤ 16*e := by
    apply le_of_mul_le_mul_right ?_ hx
    convert hlast using 1
    ring
  linarith only [hf]

/-- For every n at least four, a K4,4-free matrix exceeds the locked 5/3 edge-density scale. -/
theorem norm_graph_dense (n : ℕ) (hn : 4 ≤ n) :
    ∃ M : Fin n → Fin n → Bool,
      (¬ ∃ A B : Finset (Fin n), A.card = 4 ∧ B.card = 4 ∧
        ∀ u ∈ A, ∀ v ∈ B, M u v = true) ∧
      (1 / 16 : ℝ) * ((n : ℝ) ^ (5/3 : ℝ)) ≤
        ((Finset.univ.filter (fun z : Fin n × Fin n => M z.1 z.2 = true)).card : ℝ) := by
  classical
  obtain ⟨p, hprime, hnV, hpU⟩ := prime_cube_size n hn
  have : Fact p.Prime := ⟨hprime⟩
  have : Fintype (GaloisField p 2) := Fintype.ofFinite _
  obtain ⟨M, hfree, hedge⟩ :=
    dense_cell (normRel p) (norm_rectangle_free p) n (by omega)
  have hV := vertex_count p
  rw [norm_edges] at hedge
  exact ⟨M,hfree,finite_density_arithmetic n p _ _ hn hprime.two_le hV (hV ▸ hnV) hpU hedge⟩

end CrowdSharpNormGraph

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ZarankiewiczK44LowerExponentBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ZarankiewiczK44LowerExponentBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under za/zarankiewicz-k44-lower-exponent/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Zarankiewicz K_{4,4}-Free Balanced Bipartite Lower Growth Exponent (z(n, n; 4, 4) ≥ c · n^C for All n ≥ 4) (`zarankiewicz-k44-lower-exponent`):
    Universal lower exponent C in z(n, n; 4, 4) >= (1/16) * n^C across all n >= 4. -/
def ZarankiewiczK44LowerExponentBound (C : ℝ) : Prop :=
  C ≤ (7 / 4 : ℝ) ∧
  ∀ n : ℕ, 4 ≤ n →
    ∃ M : Fin n → Fin n → Bool,
      (¬ ∃ (A B : Finset (Fin n)),
          A.card = 4 ∧ B.card = 4 ∧ ∀ u ∈ A, ∀ v ∈ B, M u v = true) ∧
      ((1 / 16 : ℝ) * ((n : ℝ) ^ C)) ≤
        (((Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = true)).card : ℕ) : ℝ)

theorem target_bound : ZarankiewiczK44LowerExponentBound (5 / 3 : ℝ) :=
  ⟨by norm_num, CrowdSharpNormGraph.norm_graph_dense⟩

end SharpBounds

#print axioms SharpBounds.target_bound
