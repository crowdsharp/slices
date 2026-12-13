/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ElZaharSauerVerifiedChromaticThreshold (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ElZaharSauerVerifiedChromaticThreshold (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under el/el-zahar-sauer-verified-chromatic-ceiling/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/- @donor: three-color-cycle-signature | Signed odd-walk certificates for adjacency of three-color exponential graphs -/
namespace SharpBounds

-- For three colors, the signed-cycle construction follows Argento et al.,
-- Explicit 3-colorings for Exponential Graphs, DOI 10.1002/jgt.70094.
private structure OddWalk {V : Type*} (G : SimpleGraph V) where
  len : ℕ
  odd : Odd len
  vertex : ℕ → V
  next : ∀ i, G.Adj (vertex i) (vertex (i+1))
  wrap : ∀ i, vertex (i+len) = vertex i

private theorem odd_walk {V : Type*} (G : SimpleGraph V) (hG : ¬ G.Colorable 2) :
    Nonempty (OddWalk G) := by
  classical
  change ¬ G.IsBipartite at hG
  rw [SimpleGraph.isBipartite_iff_forall_walk_even_length] at hG
  push_neg at hG
  obtain ⟨v, w, ho⟩ := hG
  have hp : 0 < w.length := by obtain ⟨j,hj⟩ := ho; omega
  refine ⟨⟨w.length, ho, fun i => w.getVert (i % w.length), ?_, ?_⟩⟩
  · intro i
    have hh := Nat.mod_lt i hp
    have ha := w.adj_getVert_succ hh
    have hm : (i+1) % w.length = ((i % w.length)+1) % w.length := by
      rw [Nat.add_comm (i % w.length) 1, Nat.add_mod_mod, Nat.add_comm 1 i]
    rw [hm]
    by_cases h : i % w.length + 1 = w.length
    · rw [h] at ha
      simpa [h] using ha
    · rwa [Nat.mod_eq_of_lt (by omega : i%w.length+1 < w.length)]
  · intro i
    rw [Nat.add_mod_right]

private def delta (a b : Fin 3) : ℤ :=
  if a=b then 0 else if (a.val+1)%3=b.val then 1 else -1

private theorem delta_mod (a b : Fin 3) :
    Int.ModEq 3 (delta a b) ((b.val : ℤ)-(a.val : ℤ)) := by
  fin_cases a <;> fin_cases b <;> decide

private theorem delta_bounds (a b : Fin 3) : -1 ≤ delta a b ∧ delta a b ≤ 1 := by
  unfold delta
  split_ifs <;> constructor <;> omega

private theorem delta_cross (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) :
    delta a b + delta b c = -2 * delta a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> revert hab hbc <;> decide

private theorem delta_plain (a b c d : Fin 3) (ha : a ≠ d) (hb : b ≠ d) (hc : c ≠ d) :
    delta a b + delta b c = delta a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    revert ha hb hc <;> decide

private theorem modular_sum (l : ℕ) (f g : ℕ → ℤ) (h : ∀ i, Int.ModEq 3 (f i) (g i)) :
    Int.ModEq 3 (∑ i ∈ Finset.range l, f i) (∑ i ∈ Finset.range l, g i) := by
  induction l with
  | zero => rfl
  | succ l ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact ih.add (h l)

private theorem shift_int {l : ℕ} (f : ℕ → ℤ) (h : f l = f 0) :
    (∑ i ∈ Finset.range l, f (i+1)) = ∑ i ∈ Finset.range l, f i := by
  have h1 := Finset.sum_range_succ f l
  have h2 := Finset.sum_range_succ' f l
  omega

private theorem paired_int (l : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range (2*l), f i) = ∑ i ∈ Finset.range l, (f (2*i)+f (2*i+1)) := by
  induction l with
  | zero => simp
  | succ l ih =>
      rw [show 2*(l+1)=2*l+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      omega

private def signature {V : Type*} {H : SimpleGraph V} (p : OddWalk H) (f : V → Fin 3) : ℤ :=
  ∑ i ∈ Finset.range p.len, delta (f (p.vertex i)) (f (p.vertex (i+2)))

private def halfTrace {V : Type*} {H : SimpleGraph V} (p : OddWalk H) (f : V → Fin 3) : ℤ :=
  ∑ i ∈ Finset.range (p.len/2), delta (f (p.vertex (2*i))) (f (p.vertex (2*i+2)))

private theorem signature_mod {V : Type*} {H : SimpleGraph V} (p : OddWalk H) (f : V → Fin 3) :
    signature p f % 3 = 0 := by
  let z (i : ℕ) : ℤ := (f (p.vertex i)).val
  have hshift (i : ℕ) : z (p.len+i) = z i := by
    have he := p.wrap i
    rw [Nat.add_comm] at he
    exact congrArg (fun v => ((f v).val : ℤ)) he
  have h1 := shift_int z (by simpa only [add_zero] using hshift 0 : z p.len = z 0)
  have h2 := shift_int (fun i => z (i+1)) (hshift 1)
  have hm := modular_sum p.len (fun i => delta (f (p.vertex i)) (f (p.vertex (i+2))))
    (fun i => z (i+2)-z i) (fun i => delta_mod _ _)
  rw [Finset.sum_sub_distrib] at hm
  change (∑ i ∈ Finset.range p.len, z (i+2)) =
    (∑ i ∈ Finset.range p.len, z (i+1)) at h2
  rw [h2, h1, sub_self] at hm
  exact hm

private theorem trace_mod {V : Type*} {H : SimpleGraph V} (p : OddWalk H) (f : V → Fin 3) :
    Int.ModEq 3 (halfTrace p f) ((f (p.vertex (2*(p.len/2)))).val-(f (p.vertex 0)).val) := by
  let z (i : ℕ) : ℤ := (f (p.vertex (2*i))).val
  have htel (r : ℕ) : (∑ i ∈ Finset.range r, (z (i+1)-z i)) = z r-z 0 := by
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; omega
  have hm := modular_sum (p.len/2) (fun i => delta (f (p.vertex (2*i))) (f (p.vertex (2*i+2))))
    (fun i => z (i+1)-z i) (fun i => by
      have he : 2*(i+1)=2*i+2 := by omega
      simpa [z, he] using delta_mod (f (p.vertex (2*i))) (f (p.vertex (2*i+2))))
  rw [htel] at hm
  exact hm

private def crossOk {V : Type*} (H : SimpleGraph V) (f g : V → Fin 3) : Prop :=
  ∀ a b, H.Adj a b → f a ≠ g b

private theorem cross_swap {V : Type*} {H : SimpleGraph V} {f g : V → Fin 3}
    (h : crossOk H f g) : crossOk H g f :=
  fun a b ha => (h b a ha.symm).symm

private theorem signature_cross {V : Type*} {H : SimpleGraph V} (p : OddWalk H)
    (f g : V → Fin 3) (h : crossOk H f g) :
    -2 * signature p f =
      ∑ i ∈ Finset.range p.len, (delta (f (p.vertex i)) (g (p.vertex (i+1))) +
        delta (g (p.vertex i)) (f (p.vertex (i+1)))) := by
  let A (i : ℕ) := delta (f (p.vertex i)) (g (p.vertex (i+1)))
  let B (i : ℕ) := delta (g (p.vertex i)) (f (p.vertex (i+1)))
  have hB : B p.len = B 0 := by
    have h0 := p.wrap 0
    have h1 := p.wrap 1
    simp only [zero_add] at h0
    rw [Nat.add_comm 1 p.len] at h1
    simp [B, h0, h1]
  change _ = ∑ i ∈ Finset.range p.len, (A i+B i)
  rw [signature, Finset.mul_sum]
  calc
    _ = ∑ i ∈ Finset.range p.len, (A i+B (i+1)) :=
      Finset.sum_congr rfl fun i _ =>
        (delta_cross _ _ _ (h _ _ (p.next i)) (cross_swap h _ _ (p.next (i+1)))).symm
    _ = _ := by simp only [Finset.sum_add_distrib, shift_int B hB]

private theorem signature_eq {V : Type*} {H : SimpleGraph V} (p : OddWalk H)
    (f g : V → Fin 3) (h : crossOk H f g) : signature p f = signature p g := by
  have hf := signature_cross p f g h
  have hg := signature_cross p g f (cross_swap h)
  have hs : (∑ i ∈ Finset.range p.len,
        (delta (f (p.vertex i)) (g (p.vertex (i+1))) + delta (g (p.vertex i)) (f (p.vertex (i+1))))) =
      ∑ i ∈ Finset.range p.len,
        (delta (g (p.vertex i)) (f (p.vertex (i+1))) + delta (f (p.vertex i)) (g (p.vertex (i+1)))) :=
    Finset.sum_congr rfl (fun _ _ => add_comm _ _)
  omega

private theorem half_trace_bound {V : Type*} {H : SimpleGraph V} (p : OddWalk H)
    (f g : V → Fin 3) (h : crossOk H f g) :
    signature p f - 1 ≤ halfTrace p f + halfTrace p g ∧
      halfTrace p f + halfTrace p g ≤ signature p f + 1 := by
  let r := p.len/2
  have hlen : p.len = 2*r+1 := by obtain ⟨i,hi⟩ := p.odd; dsimp [r]; omega
  let D (i : ℕ) := delta (f (p.vertex i)) (g (p.vertex (i+1))) +
    delta (g (p.vertex i)) (f (p.vertex (i+1)))
  have hs := signature_cross p f g h
  change -2*signature p f = ∑ i ∈ Finset.range p.len, D i at hs
  rw [hlen, Finset.sum_range_succ, paired_int] at hs
  have hd (i : ℕ) : D (2*i)+D (2*i+1) =
      -2*(delta (f (p.vertex (2*i))) (f (p.vertex (2*i+2))) +
          delta (g (p.vertex (2*i))) (g (p.vertex (2*i+2)))) := by
    have ha := delta_cross (f (p.vertex (2*i))) (g (p.vertex (2*i+1))) (f (p.vertex (2*i+2)))
      (h _ _ (p.next _)) (cross_swap h _ _ (p.next (2*i+1)))
    have hb := delta_cross (g (p.vertex (2*i))) (f (p.vertex (2*i+1))) (g (p.vertex (2*i+2)))
      (cross_swap h _ _ (p.next _)) (h _ _ (p.next (2*i+1)))
    dsimp [D]
    rw [show 2*i+1+1=2*i+2 by omega]
    omega
  simp_rw [hd, ← Finset.mul_sum, Finset.sum_add_distrib] at hs
  change -2*signature p f = -2*(halfTrace p f+halfTrace p g)+D (2*r) at hs
  have hl := delta_bounds (f (p.vertex (2*r))) (g (p.vertex (2*r+1)))
  have hr := delta_bounds (g (p.vertex (2*r))) (f (p.vertex (2*r+1)))
  dsimp [D] at hs
  omega

private def cycleColor {V : Type*} {H : SimpleGraph V} (p : OddWalk H)
    (f : V → Fin 3) : Fin 3 :=
  if 2*halfTrace p f < signature p f then f (p.vertex 0) else f (p.vertex (2*(p.len/2)))

private theorem different_trace {V : Type*} {H : SimpleGraph V} (p : OddWalk H)
    (f : V → Fin 3)
    (hne : f (p.vertex 0) ≠ f (p.vertex (2*(p.len/2)))) : 2*halfTrace p f ≠ signature p f := by
  have hm := trace_mod p f
  change halfTrace p f % 3 = _ at hm
  have hs := signature_mod p f
  have h1 := (f (p.vertex 0)).isLt
  have h2 := (f (p.vertex (2*(p.len/2)))).isLt
  have hv : (f (p.vertex 0)).val ≠ (f (p.vertex (2*(p.len/2)))).val := fun h => hne (Fin.ext h)
  intro he
  omega

private theorem cycleColor_adj {V : Type*} {H : SimpleGraph V} (p : OddWalk H)
    (f g : V → Fin 3) (hf : Even (signature p f)) (h : crossOk H f g) :
    cycleColor p f ≠ cycleColor p g := by
  let r := p.len/2
  have hl : p.len = 2*r+1 := by obtain ⟨i,hi⟩ := p.odd; dsimp [r]; omega
  have hend : p.vertex (2*r+1) = p.vertex 0 := by rw [← hl]; simpa using p.wrap 0
  have he : H.Adj (p.vertex (2*r)) (p.vertex 0) := hend ▸ p.next (2*r)
  have hc₁ := h _ _ he
  have hc₂ := h _ _ he.symm
  have hsame := signature_eq p f g h
  have hb := half_trace_bound p f g h
  obtain ⟨s, hs⟩ := hf
  by_cases ef : f (p.vertex 0) = f (p.vertex (2*r))
  · have he : cycleColor p f = f (p.vertex 0) := by
      unfold cycleColor
      split
      · rfl
      · exact ef.symm
    rw [he]
    unfold cycleColor
    split
    · exact ef.symm ▸ hc₁
    · exact hc₂
  · by_cases eg : g (p.vertex 0) = g (p.vertex (2*r))
    · have he : cycleColor p g = g (p.vertex 0) := by
        unfold cycleColor
        split
        · rfl
        · exact eg.symm
      rw [he]
      unfold cycleColor
      split
      · exact eg.symm ▸ hc₂
      · exact hc₁
    · have hf' := different_trace p f ef
      have hg' := different_trace p g eg
      unfold cycleColor
      split <;> split
      · exfalso; omega
      · exact hc₂
      · exact hc₁
      · exfalso; omega

example : delta (0 : Fin 3) 1 = 1 := by decide

end SharpBounds
/- @end_donor -/

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — El-Zahar–Sauer Tensor-Product Chromatic Theorem (min(χ(G), χ(H)) ≤ 4 ⟹ χ(G × H) = min(χ(G), χ(H))) (`summit-el-zahar-sauer-chromatic-product-four`):
    While Shitov (2019) disproved Hedetniemi's Conjecture for huge chromatic numbers, M. El-Zahar & N. W. Sauer (Combinatorica 1985) proved that Hedetniemi's equality HOLDS unconditionally whenever min(χ(G), χ(H)) ≤ 4: if neither G nor H is 3-colorable, their categorical tensor product G × H is NEVER 3-colorable!
    Export required in `SharpBoundsTarget.lean`:
      `theorem hedetniemi_through_three : low_color_obstruction := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-el-zahar-sauer-chromatic-product-four/`. -/
def isProperColoring {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (c : Fin n → Fin k) : Prop :=
  ∀ u v : Fin n, G.Adj u v → c u ≠ c v

def low_color_obstruction : Prop :=
  ∀ (n m k : ℕ), k ≤ 3 →
    ∀ (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
      (¬ ∃ cG : Fin n → Fin k, isProperColoring G k cG) →
      (¬ ∃ cH : Fin m → Fin k, isProperColoring H k cH) →
      (¬ ∃ cP : Fin n × Fin m → Fin k,
        ∀ p q : Fin n × Fin m, G.Adj p.1 q.1 ∧ H.Adj p.2 q.2 → cP p ≠ cP q)

private theorem compatible_walk {V : Type*} (H : SimpleGraph V) (hH : ¬ H.Colorable 3)
    (f g : V → Fin 3) (h : crossOk H f g) : ∃ p : OddWalk H, Even (signature p f) := by
  classical
  let D := {v : V | f v ≠ g v}
  let Q := H.induce D
  have hQ : ¬ Q.Colorable 2 := by
    rintro ⟨c⟩
    let color (v : V) : Fin 3 :=
      if hv : v ∈ D then (if c ⟨v,hv⟩ = 0 then f v else g v) else f v
    apply hH
    refine ⟨SimpleGraph.Coloring.mk color (fun {u v} he => ?_)⟩
    by_cases hu : u ∈ D <;> by_cases hv : v ∈ D
    · have hn : c ⟨u,hu⟩ ≠ c ⟨v,hv⟩ := c.valid (show Q.Adj ⟨u,hu⟩ ⟨v,hv⟩ from he)
      rw [show color u = (if c ⟨u,hu⟩ = 0 then f u else g u) from dif_pos hu,
        show color v = (if c ⟨v,hv⟩ = 0 then f v else g v) from dif_pos hv]
      by_cases ha : c ⟨u,hu⟩ = 0 <;> by_cases hb : c ⟨v,hv⟩ = 0
      · exact (hn (ha.trans hb.symm)).elim
      · simpa only [ha, hb, ite_true, ite_false] using h u v he
      · simpa only [ha, hb, ite_true, ite_false] using cross_swap h u v he
      · have ha' : (c ⟨u,hu⟩).val ≠ 0 := fun he => ha (Fin.ext he)
        have hb' : (c ⟨v,hv⟩).val ≠ 0 := fun he => hb (Fin.ext he)
        exact (hn (Fin.ext (by have := (c ⟨u,hu⟩).isLt; have := (c ⟨v,hv⟩).isLt; omega))).elim
    · have heq : f v = g v := by simpa [D] using hv
      rw [show color u = (if c ⟨u,hu⟩ = 0 then f u else g u) from dif_pos hu,
        show color v = f v from dif_neg hv]
      split
      · exact heq ▸ h u v he
      · exact cross_swap h u v he
    · have heq : f u = g u := by simpa [D] using hu
      rw [show color u = f u from dif_neg hu,
        show color v = (if c ⟨v,hv⟩ = 0 then f v else g v) from dif_pos hv]
      split
      · exact heq ▸ cross_swap h u v he
      · exact h u v he
    · have heq : f v = g v := by simpa [D] using hv
      rw [show color u = f u from dif_neg hu, show color v = f v from dif_neg hv]
      exact heq ▸ h u v he
  obtain ⟨w⟩ := odd_walk Q hQ
  let p : OddWalk H := ⟨w.len, w.odd, fun i => (w.vertex i).val, w.next,
    fun i => congrArg Subtype.val (w.wrap i)⟩
  have hp (i : ℕ) : f (p.vertex i) ≠ g (p.vertex i) := (w.vertex i).property
  let E (i : ℕ) := delta (f (p.vertex i)) (f (p.vertex (i+1)))
  have he (i : ℕ) : delta (f (p.vertex i)) (f (p.vertex (i+2))) = E i+E (i+1) :=
    (delta_plain _ _ _ _ (h _ _ (p.next i)) (hp (i+1)) (h _ _ (p.next (i+1)).symm)).symm
  have h0 := p.wrap 0
  have h1 := p.wrap 1
  simp only [zero_add] at h0
  rw [Nat.add_comm 1 p.len] at h1
  have hE : E p.len = E 0 := by simp [E, h0, h1]
  refine ⟨p, ∑ i ∈ Finset.range p.len, E i, ?_⟩
  simp only [signature, he, Finset.sum_add_distrib, shift_int E hE]

private theorem color_three_of_product {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (hH : ¬ H.Colorable 3) (c : V → W → Fin 3)
    (h : ∀ u v, G.Adj u v → crossOk H (c u) (c v)) : G.Colorable 3 := by
  classical
  let P (C : G.ConnectedComponent) :=
    ∃ u v, G.connectedComponentMk u = C ∧ G.Adj u v
  have hcycle (C : G.ConnectedComponent) (hc : P C) :
      ∃ p : OddWalk H, ∀ u, G.connectedComponentMk u = C → Even (signature p (c u)) := by
    obtain ⟨u,v,hu,he⟩ := hc
    obtain ⟨p,hp⟩ := compatible_walk H hH (c u) (c v) (h u v he)
    refine ⟨p, fun x hx => ?_⟩
    have hr : G.Reachable x u := SimpleGraph.ConnectedComponent.exact (hx.trans hu.symm)
    obtain ⟨path⟩ := hr
    have hsame {a b : V} (w : G.Walk a b) : signature p (c a) = signature p (c b) := by
      induction w with
      | nil => rfl
      | cons hab w ih => exact (signature_eq p _ _ (h _ _ hab)).trans ih
    exact (hsame path).symm ▸ hp
  let col (C : G.ConnectedComponent) (u : V) :=
    if hc : P C then cycleColor (Classical.choose (hcycle C hc)) (c u) else (0:Fin 3)
  refine ⟨SimpleGraph.Coloring.mk (fun u => col (G.connectedComponentMk u) u) (fun {u v} he => ?_)⟩
  have heq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj he
  rw [← heq]
  have hc : P (G.connectedComponentMk u) := ⟨u,v,rfl,he⟩
  simp only [col, dif_pos hc]
  apply cycleColor_adj
  · exact Classical.choose_spec (hcycle _ hc) _ rfl
  · exact h u v he

private theorem wrap_multiple {V : Type*} {G : SimpleGraph V} (p : OddWalk G) (j n : ℕ) :
    p.vertex (j+p.len*n) = p.vertex j := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, p.wrap, ih]

private theorem two_color_period (f : ℕ → Fin 2) (h : ∀ i, f i ≠ f (i+1)) (n : ℕ) :
    (f n).val = if n % 2 = 0 then (f 0).val else 1-(f 0).val := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hne : (f n).val ≠ (f (n+1)).val := fun hval => h n (Fin.ext hval)
      have h0 := (f 0).isLt
      have hn := (f n).isLt
      have hnext := (f (n+1)).isLt
      by_cases he : n%2=0
      · have hm : ¬(n+1)%2=0 := by omega
        rw [if_neg hm]
        simp only [he, ite_true] at ih
        omega
      · have hm : (n+1)%2=0 := by omega
        rw [if_pos hm]
        simp only [he, ite_false] at ih
        omega

theorem hedetniemi_through_three : low_color_obstruction := by
  classical
  intro n m k hk G H hn hm ⟨c,hc⟩
  have hk' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hk' with rfl | rfl | rfl | rfl
  · have hn0 : 0 < n := by
      by_contra! h
      have he : n=0 := by omega
      subst n
      exact hn ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    have hm0 : 0 < m := by
      by_contra! h
      have he : m=0 := by omega
      subst m
      exact hm ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    exact Fin.elim0 (c (⟨0,hn0⟩,⟨0,hm0⟩))
  · have hG : ∃ u v, G.Adj u v := by
      by_contra! h
      exact hn ⟨fun _ => 0, fun u v he => (h u v he).elim⟩
    have hH : ∃ u v, H.Adj u v := by
      by_contra! h
      exact hm ⟨fun _ => 0, fun u v he => (h u v he).elim⟩
    obtain ⟨u,v,he⟩ := hG
    obtain ⟨a,b,hh⟩ := hH
    exact hc (u,a) (v,b) ⟨he,hh⟩ (Subsingleton.elim _ _)
  · have hG : ¬ G.Colorable 2 := fun ⟨g⟩ => hn ⟨g, fun _ _ he => g.valid he⟩
    have hH : ¬ H.Colorable 2 := fun ⟨g⟩ => hm ⟨g, fun _ _ he => g.valid he⟩
    obtain ⟨p⟩ := odd_walk G hG
    obtain ⟨q⟩ := odd_walk H hH
    let f (i : ℕ) := c (p.vertex i, q.vertex i)
    have h := two_color_period f (fun i => hc _ _ ⟨p.next i,q.next i⟩) (p.len*q.len)
    have hw : f (p.len*q.len) = f 0 := by
      have hp := wrap_multiple p 0 q.len
      have hq := wrap_multiple q 0 p.len
      simp only [zero_add] at hp hq
      rw [Nat.mul_comm q.len p.len] at hq
      simp [f,hp,hq]
    have ho : (p.len*q.len)%2=1 := Nat.odd_iff.mp (p.odd.mul q.odd)
    rw [hw, if_neg (by omega : ¬(p.len*q.len)%2=0)] at h
    omega
  · have hH : ¬ H.Colorable 3 := fun ⟨g⟩ => hm ⟨g, fun _ _ he => g.valid he⟩
    obtain ⟨g⟩ := color_three_of_product G H hH (fun u v => c (u,v))
      (fun u v he a b hh => hc (u,a) (v,b) ⟨he,hh⟩)
    exact hn ⟨g, fun _ _ he => g.valid he⟩


end SharpBounds

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Maximum Universal Hedetniemi Equality Threshold (∀ χ(G), χ(H) ≥ C ⟹ χ(G × H) ≥ C, Sharp C ≤ 4) (`el-zahar-sauer-verified-chromatic-ceiling`):
    Integer threshold C ∈ [3, 4] such that for every 1 ≤ k < C, non-k-colorability of G and H forces non-k-colorability of G × H. -/
def ElZaharSauerVerifiedChromaticThreshold (C : ℝ) : Prop :=
  1 ≤ C ∧ C ≤ 4 ∧
  ∀ (n m k : ℕ), 1 ≤ k → (k : ℝ) < C →
    ∀ (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
      (¬ ∃ cG : Fin n → Fin k, ∀ u v, G.Adj u v → cG u ≠ cG v) →
      (¬ ∃ cH : Fin m → Fin k, ∀ u v, H.Adj u v → cH u ≠ cH v) →
      (¬ ∃ cP : Fin n × Fin m → Fin k,
        ∀ p q : Fin n × Fin m, G.Adj p.1 q.1 ∧ H.Adj p.2 q.2 → cP p ≠ cP q)

theorem target_bound : ElZaharSauerVerifiedChromaticThreshold (4 : ℝ) := by
  refine ⟨by norm_num, le_rfl, ?_⟩
  intro n m k _ hk
  have hkn : k < 4 := by exact_mod_cast hk
  exact hedetniemi_through_three n m k (Nat.le_of_lt_succ hkn)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
