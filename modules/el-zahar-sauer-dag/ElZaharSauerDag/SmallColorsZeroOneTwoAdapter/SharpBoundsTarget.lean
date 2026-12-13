import ElZaharSauerDag.Specs
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.Push

/- Reuses CrowdSharp record 55555 (ChubbyChaCha), https://crowdsharp.org/api/export/record/55555. -/
namespace ElZaharSauerDag.SmallColorsZeroOneTwoAdapter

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

theorem small_colors_012_ok : Specs.SmallColorsZeroOneTwoAdapterSpec := by
  classical
  intro n m k hk G H hn hm ⟨c,hc⟩
  have hk' : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hk' with rfl | rfl | rfl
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

#print axioms small_colors_012_ok

end ElZaharSauerDag.SmallColorsZeroOneTwoAdapter
