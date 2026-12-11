import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Push
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Gibbard–Satterthwaite Dictatorship Threshold on Candidate Count (|𝒜| ≥ C Forces Dictatorship, Sharp C = 3) (`gibbard-satterthwaite-min-alternatives`):
    Smallest candidate threshold C ≥ 3 above which every 3-voter surjective strategy-proof rule on Fin m (m ≥ C) is dictatorial (while m = 2 admits non-dictatorial majority rule). -/
def GibbardSatterthwaiteMinAlternativesBound (C : ℝ) : Prop :=
  2 < C ∧
  (∃ f2 : (Fin 3 → Equiv.Perm (Fin 2)) → Fin 2,
    Function.Surjective f2 ∧
    (∀ (P : Fin 3 → Equiv.Perm (Fin 2)) (i : Fin 3) (r' : Equiv.Perm (Fin 2)),
      ¬ (P i (f2 P) < P i (f2 (Function.update P i r')))) ∧
    (¬ ∃ d : Fin 3, ∀ (P : Fin 3 → Equiv.Perm (Fin 2)) (a : Fin 2),
      a ≠ f2 P → P d a < P d (f2 P))) ∧
  (∀ m : ℕ, C ≤ (m : ℝ) →
    ∀ f : (Fin 3 → Equiv.Perm (Fin m)) → Fin m,
      Function.Surjective f →
      (∀ (P : Fin 3 → Equiv.Perm (Fin m)) (i : Fin 3) (r' : Equiv.Perm (Fin m)),
        ¬ (P i (f P) < P i (f (Function.update P i r')))) →
      ∃ d : Fin 3, ∀ (P : Fin 3 → Equiv.Perm (Fin m)) (a : Fin m),
        a ≠ f P → P d a < P d (f P))

end SharpBounds

namespace SharpBounds
private abbrev Ball (m : ℕ) := Equiv.Perm (Fin m)
private abbrev Prof (n m : ℕ) := Fin n → Ball m
private abbrev SP {n m : ℕ} (f : Prof n m → Fin m) :=
  ∀ (P : Prof n m) (i : Fin n) (r : Ball m), ¬ P i (f P) < P i (f (Function.update P i r))

private theorem elevateOne {n m} {f : Prof n m → Fin m} (hs : SP f)
    (P : Prof n m) (i : Fin n) (r : Ball m)
    (H : ∀ b, r (f P) < r b → P i (f P) < P i b) : f (Function.update P i r)=f P := by
  let Q := Function.update P i r
  have back : Function.update Q i (P i)=P := by simp [Q]
  have hh := hs Q i (P i)
  rw [back,show Q i=r from Function.update_self _ _ _] at hh
  by_contra h
  exact hs P i r (H _ (lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm (r.injective.ne h))))

private theorem elevate {n m} {f : Prof n m → Fin m} (hs : SP f)
    {P Q : Prof n m} {a : Fin m} (ha : f P=a)
    (H : ∀ i b, Q i a < Q i b → P i a < P i b) : f Q=a := by
  classical
  let mix (s : Finset (Fin n)) : Prof n m := fun i => if i ∈ s then Q i else P i
  have go (s : Finset (Fin n)) : f (mix s)=a := by
    induction s using Finset.induction_on with
    | empty => simpa [mix] using ha
    | @insert i s hi ih =>
      have eqn : mix (insert i s)=Function.update (mix s) i (Q i) := by
        funext j
        by_cases h : j=i
        · subst j; simp [mix]
        · simp [mix,h,Function.update_of_ne]
      rw [eqn,elevateOne hs,ih]
      intro b hb
      rw [ih] at hb ⊢
      simpa [mix,hi] using H i b hb
  simpa [mix] using go Finset.univ

private theorem unanimous {n m} {f : Prof n m → Fin m} (hs : SP f)
    (onto : Function.Surjective f) (P : Prof n m) (a : Fin m)
    (ha : ∀ i b, ¬P i a<P i b) : f P=a := by
  obtain ⟨Q,h⟩ := onto a
  exact elevate hs h fun i b hb => False.elim (ha i b hb)

private abbrev Front {m} (r : Ball m) (a b : Fin m) :=
  r b < r a ∧ ∀ x, x≠a → x≠b → r x < r b
private abbrev Three {m} (r : Ball m) (a b c : Fin m) :=
  r b < r a ∧ r c < r b ∧ ∀ x, x≠a → x≠b → x≠c → r x<r c

private theorem third {m} (hm : 3 ≤ m) (a b : Fin m) : ∃ c, c≠a ∧ c≠b := by
  let x : Fin m := ⟨0,by omega⟩
  let y : Fin m := ⟨1,by omega⟩
  let z : Fin m := ⟨2,by omega⟩
  have h₁ : x≠y := by intro e; have := congrArg Fin.val e; dsimp [x,y] at this; omega
  have h₂ : x≠z := by intro e; have := congrArg Fin.val e; dsimp [x,z] at this; omega
  have h₃ : y≠z := by intro e; have := congrArg Fin.val e; dsimp [y,z] at this; omega
  by_contra! h
  have A := h x
  have B := h y
  have D := h z
  grind

private theorem threeExists {m} (hm : 3 ≤ m) {a b c : Fin m}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) : ∃ r, Three r a b c := by
  let u : Fin m := ⟨m-1,by omega⟩
  let v : Fin m := ⟨m-2,by omega⟩
  let w : Fin m := ⟨m-3,by omega⟩
  have hv : v<u := by change m-2<m-1; omega
  have hw : w<v := by change m-3<m-2; omega
  let r := Equiv.swap a u
  have ra : r a=u := Equiv.swap_apply_left _ _
  let s := r.trans (Equiv.swap (r b) v)
  have sb : s b=v := Equiv.swap_apply_left _ _
  have sa : s a=u := by
    change Equiv.swap (r b) v (r a)=u
    rw [Equiv.swap_apply_of_ne_of_ne (r.injective.ne hab) (ra ▸ hv.ne'),ra]
  let t := s.trans (Equiv.swap (s c) w)
  have tc : t c=w := Equiv.swap_apply_left _ _
  have tb : t b=v := by
    change Equiv.swap (s c) w (s b)=v
    rw [Equiv.swap_apply_of_ne_of_ne (s.injective.ne hbc) (sb ▸ hw.ne'),sb]
  have ta : t a=u := by
    change Equiv.swap (s c) w (s a)=u
    rw [Equiv.swap_apply_of_ne_of_ne (s.injective.ne hac) (sa ▸ (hw.trans hv).ne'),sa]
  refine ⟨t,?_,?_,?_⟩
  · simpa only [tb,ta] using hv
  · simpa only [tc,tb] using hw
  · intro x xa xb xc
    have h₁ : t x≠u := ta ▸ t.injective.ne xa
    have h₂ : t x≠v := tb ▸ t.injective.ne xb
    have h₃ : t x≠w := tc ▸ t.injective.ne xc
    rw [tc]
    have ex1 : (t x).val≠m-1 := fun h => h₁ (Fin.ext h)
    have ex2 : (t x).val≠m-2 := fun h => h₂ (Fin.ext h)
    have ex3 : (t x).val≠m-3 := fun h => h₃ (Fin.ext h)
    have bound := (t x).isLt
    change (t x).val<m-3
    omega

private theorem frontExists {m} (hm : 3≤m) {a b : Fin m} (hab : a≠b) : ∃ r, Front r a b := by
  obtain ⟨c,ca,cb⟩ := third hm a b
  obtain ⟨r,ab,bc,low⟩ := threeExists hm hab ca.symm cb.symm
  refine ⟨r,ab,fun x xa xb => ?_⟩
  by_cases e : x=c
  · simpa [e] using bc
  · exact (low x xa xb e).trans bc

private theorem paretoRule {n m} {f : Prof n m → Fin m} (hm : 3≤m) (hs : SP f) (onto : Function.Surjective f)
    {P : Prof n m} {a b : Fin m} (hab : a≠b) (h : ∀ i, P i b<P i a) : f P≠b := by
  intro e
  obtain ⟨r,ab,low⟩ := frontExists hm hab
  let Q : Prof n m := fun _ => r
  have eqb : f Q=b := elevate hs e (by
    intro i x hx
    change r b<r x at hx
    by_cases ha : x=a
    · simpa [ha] using h i
    · by_cases hb : x=b
      · subst x; exact False.elim (lt_irrefl _ hx)
      · exact False.elim ((low x ha hb).asymm hx))
  have eqa : f Q=a := unanimous hs onto Q a (by
    intro i x hx
    change r a<r x at hx
    by_cases ha : x=a
    · subst x; exact lt_irrefl _ hx
    · by_cases hb : x=b
      · subst x; exact ab.asymm hx
      · exact ((low x ha hb).trans ab).asymm hx)
  exact hab (eqa.symm.trans eqb)

private abbrev Pat {n m} (P : Prof n m) (a b : Fin m) (s : Set (Fin n)) :=
  ∀ i, P i b<P i a ↔ i∈s

private abbrev Win {n m} (f : Prof n m → Fin m) (a b : Fin m) (s : Set (Fin n)) :=
  ∀ P, Pat P a b s → f P≠b

private theorem reversePat {n m} {P : Prof n m} {a b : Fin m} {s : Set (Fin n)}
    (ab : a≠b) (h : Pat P a b s) : Pat P b a sᶜ := by
  intro i
  have ne := (P i).injective.ne ab
  change P i a<P i b ↔ ¬i∈s
  rw [← h i]
  exact ⟨fun t => t.asymm,fun t => lt_of_le_of_ne (le_of_not_gt t) ne⟩

private theorem danger {m} {q : Ball m} {a b x : Fin m}
    (front : Front q a b ∨ Front q b a) (h : q a<q x) : x=b := by
  by_contra xb
  have xa : x≠a := fun e => h.ne (congrArg q e.symm)
  rcases front with f | f
  · exact ((f.2 x xa xb).trans f.1).asymm h
  · exact (f.2 x xb xa).asymm h

private theorem decision {n m} (hm : 3≤m) {f : Prof n m → Fin m} (hs : SP f) (onto : Function.Surjective f)
    {a b : Fin m} (ab : a≠b) (s : Set (Fin n)) : Win f a b s ∨ Win f b a sᶜ := by
  classical
  obtain ⟨ra,ha⟩ := frontExists hm ab
  obtain ⟨rb,hb⟩ := frontExists hm ab.symm
  let Q : Prof n m := fun i => if i∈s then ra else rb
  have front (i) : Front (Q i) a b ∨ Front (Q i) b a := by
    by_cases h : i∈s
    · left; simpa only [Q,if_pos h] using ha
    · right; simpa only [Q,if_neg h] using hb
  have pat : Pat Q a b s := by
    intro i
    by_cases h : i∈s
    · simp [Q,h,ha.1]
    · simp [Q,h,hb.1.asymm]
  have pair : f Q=a ∨ f Q=b := by
    by_contra! h
    exact paretoRule hm hs onto h.1.symm (fun i => by
      rcases front i with t | t
      · exact (t.2 _ h.1 h.2).trans t.1
      · exact t.2 _ h.2 h.1) rfl
  rcases pair with h | h
  · left
    intro P pref eqn
    have e : f Q=b := elevate hs eqn (by
      intro i x hx
      have xb := danger (front i).symm hx
      subst x
      exact (pref i).mpr ((pat i).mp hx))
    exact ab (h.symm.trans e)
  · right
    intro P pref eqn
    have e : f Q=a := elevate hs eqn (by
      intro i x hx
      have xb := danger (front i) hx
      subst x
      exact (pref i).mpr ((reversePat ab pat i).mp hx))
    exact ab (e.symm.trans h)

private abbrev InThree {m} (r : Ball m) (a b c : Fin m) :=
  ∀ x, x≠a → x≠b → x≠c → r x<r a ∧ r x<r b ∧ r x<r c

private theorem cycle {n m} (hm : 3≤m) {f : Prof n m → Fin m} (hs : SP f) (onto : Function.Surjective f)
    {a b c : Fin m} (ab : a≠b) (ac : a≠c) (bc : b≠c) {s t u : Set (Fin n)}
    (compat : ∀ i, (i∈s ∨ i∈t ∨ i∈u) ∧ ¬(i∈s ∧ i∈t ∧ i∈u))
    (w₁ : Win f a b s) (w₂ : Win f b c t) (w₃ : Win f c a u) : False := by
  classical
  have rankings (i : Fin n) : ∃ r : Ball m, InThree r a b c ∧
      (r b<r a ↔ i∈s) ∧ (r c<r b ↔ i∈t) ∧ (r a<r c ↔ i∈u) := by
    have valid := compat i
    by_cases S : i∈s <;> by_cases T : i∈t <;> by_cases U : i∈u
    · tauto
    · obtain ⟨r,h₁,h₂,h₃⟩ := threeExists hm ab ac bc
      refine ⟨r,?_,?_⟩
      · intro d da db dc
        have h₄ := h₃ d da db dc
        exact ⟨(h₄.trans h₂).trans h₁, h₄.trans h₂, h₄⟩
      · simp [S,T,U,h₁,h₂,h₂.trans h₁,h₁.asymm,h₂.asymm,(h₂.trans h₁).asymm]
    · obtain ⟨r,h₁,h₂,h₃⟩ := threeExists hm ac.symm bc.symm ab
      refine ⟨r,?_,?_⟩
      · intro d da db dc
        have h₄ := h₃ d dc da db
        exact ⟨h₄.trans h₂, h₄, (h₄.trans h₂).trans h₁⟩
      · simp [S,T,U,h₁,h₂,h₂.trans h₁,h₁.asymm,h₂.asymm,(h₂.trans h₁).asymm]
    · obtain ⟨r,h₁,h₂,h₃⟩ := threeExists hm ac ab bc.symm
      refine ⟨r,?_,?_⟩
      · intro d da db dc
        have h₄ := h₃ d da dc db
        exact ⟨(h₄.trans h₂).trans h₁, h₄, h₄.trans h₂⟩
      · simp [S,T,U,h₁,h₂,h₂.trans h₁,h₁.asymm,h₂.asymm,(h₂.trans h₁).asymm]
    · obtain ⟨r,h₁,h₂,h₃⟩ := threeExists hm bc ab.symm ac.symm
      refine ⟨r,?_,?_⟩
      · intro d da db dc
        have h₄ := h₃ d db dc da
        exact ⟨h₄, (h₄.trans h₂).trans h₁, h₄.trans h₂⟩
      · simp [S,T,U,h₁,h₂,h₂.trans h₁,h₁.asymm,h₂.asymm,(h₂.trans h₁).asymm]
    · obtain ⟨r,h₁,h₂,h₃⟩ := threeExists hm ab.symm bc ac
      refine ⟨r,?_,?_⟩
      · intro d da db dc
        have h₄ := h₃ d db da dc
        exact ⟨h₄.trans h₂, (h₄.trans h₂).trans h₁, h₄⟩
      · simp [S,T,U,h₁,h₂,h₂.trans h₁,h₁.asymm,h₂.asymm,(h₂.trans h₁).asymm]
    · obtain ⟨r,h₁,h₂,h₃⟩ := threeExists hm bc.symm ac.symm ab.symm
      refine ⟨r,?_,?_⟩
      · intro d da db dc
        have h₄ := h₃ d dc db da
        exact ⟨h₄, h₄.trans h₂, (h₄.trans h₂).trans h₁⟩
      · simp [S,T,U,h₁,h₂,h₂.trans h₁,h₁.asymm,h₂.asymm,(h₂.trans h₁).asymm]
    · tauto
  choose P hp using rankings
  have hb := w₁ P fun i => (hp i).2.1
  have hc := w₂ P fun i => (hp i).2.2.1
  have ha := w₃ P fun i => (hp i).2.2.2
  exact paretoRule hm hs onto ha.symm (fun i => ((hp i).1 _ ha hb hc).1) rfl

private abbrev Wins {n m} (f : Prof n m → Fin m) (s : Set (Fin n)) :=
  ∀ {a b : Fin m}, a≠b → Win f a b s

private theorem neutrality {n m} (hm : 3≤m) {f : Prof n m → Fin m} (hs : SP f) (onto : Function.Surjective f)
    {a b : Fin m} (ab : a≠b) {s : Set (Fin n)} (w : Win f a b s) : Wins f s := by
  have full {x y : Fin m} (xy : x≠y) : Win f x y Set.univ := by
    intro P pat
    exact paretoRule hm hs onto xy fun i => (pat i).mpr trivial
  have right {x y z : Fin m} (xy : x≠y) (xz : x≠z) (yz : y≠z) (h : Win f x y s) : Win f x z s := by
    rcases decision hm hs onto xz s with h'|h'
    · exact h'
    · exact False.elim (cycle hm hs onto xy xz yz (fun i => by simp) h (full yz) h')
  have left {x y z : Fin m} (xy : x≠y) (xz : x≠z) (yz : y≠z) (h : Win f x y s) : Win f z y s := by
    rcases decision hm hs onto yz.symm s with h'|h'
    · exact h'
    · exact False.elim (cycle hm hs onto xy xz yz (fun i => by simp) h h' (full xz.symm))
  have flip {x y : Fin m} (xy : x≠y) (h : Win f x y s) : Win f y x s := by
    obtain ⟨z,zx,zy⟩ := third hm x y
    have xz := right xy zx.symm zy.symm h
    have yz := left zx.symm xy zy xz
    exact right zy.symm xy.symm zx yz
  intro x y xy
  by_cases xb : x=b
  · subst x
    have ba := flip ab w
    by_cases ya : y=a
    · subst y; exact ba
    · exact right ab.symm xy (Ne.symm ya) ba
  · have xwins : Win f x b s := by
      by_cases xa : x=a
      · subst x; exact w
      · exact left ab (Ne.symm xa) (Ne.symm xb) w
    by_cases yb : y=b
    · subst y; exact xwins
    · exact right xb xy (Ne.symm yb) xwins

private theorem socialChoice {n m} {f : Prof n m → Fin m} (hs : SP f) (onto : Function.Surjective f)
    (hm : 3≤m) (hn : n=2 ∨ n=3) : ∃ d : Fin n, ∀ P : Prof n m, ∀ a, a≠f P → P d a<P d (f P) := by
  classical
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let c : Fin m := ⟨2,by omega⟩
  have ab : a≠b := by intro e; have := congrArg Fin.val e; dsimp [a,b] at this; omega
  have ac : a≠c := by intro e; have := congrArg Fin.val e; dsimp [a,c] at this; omega
  have bc : b≠c := by intro e; have := congrArg Fin.val e; dsimp [b,c] at this; omega
  have either' (s : Set (Fin n)) : Wins f s ∨ Wins f sᶜ := by
    rcases decision hm hs onto ab s with h|h
    · exact Or.inl (neutrality hm hs onto ab h)
    · exact Or.inr (neutrality hm hs onto ab.symm h)
  have noDisjoint {s t : Set (Fin n)} (ws : Wins f s) (wt : Wins f t)
      (dis : ∀ i, ¬(i∈s ∧ i∈t)) : False := by
    have allW : Win f c a Set.univ := fun P pat => paretoRule hm hs onto ac.symm fun i => (pat i).mpr trivial
    exact cycle hm hs onto ab ac bc (fun i => by simpa using dis i) (ws ab) (wt bc) allW
  have up {s t : Set (Fin n)} (ws : Wins f s) (sub : s⊆t) : Wins f t := by
    rcases either' t with h|h
    · exact h
    · exact False.elim (noDisjoint ws h fun i hi => hi.2 (sub hi.1))
  let s (j : ℕ) : Set (Fin n) := {i | i.val=j}
  have pick : ∃ j : Fin n, Wins f (s j.val) := by
    by_contra! nh
    have lose (k : ℕ) : Wins f (s k)ᶜ := by
      rcases either' (s k) with w|w
      · by_cases hk : k<n
        · exact False.elim ((nh ⟨k,hk⟩) w)
        · exact False.elim (noDisjoint w w (by intro i hi; have eqn : i.val=k := hi.1; omega))
      · exact w
    apply cycle hm hs onto ab ac bc (s:=(s 0)ᶜ) (t:=(s 1)ᶜ) (u:=(s 2)ᶜ) ?_ ((lose 0) ab) ((lose 1) bc) ((lose 2) ac.symm)
    intro i
    change (i.val≠0 ∨ i.val≠1 ∨ i.val≠2) ∧ ¬(i.val≠0 ∧ i.val≠1 ∧ i.val≠2)
    have := i.isLt
    omega
  obtain ⟨d,wd⟩ := pick
  refine ⟨d,fun P z hz => ?_⟩
  by_contra hn
  have less : P d (f P)<P d z := lt_of_le_of_ne (le_of_not_gt hn) ((P d).injective.ne hz.symm)
  let yes : Set (Fin n) := {i | P i (f P)<P i z}
  have wyes : Wins f yes := up wd (fun i hi => by
    have e : i=d := Fin.ext hi
    simpa [e,yes] using less)
  exact wyes hz P (fun _ => Iff.rfl) rfl

private def countVote (v : Fin 3 → Bool) : Fin 2 :=
  if (v 0 && v 1) || (v 0 && v 2) || (v 1 && v 2) then 1 else 0

private def votes (P : Prof 3 2) (i : Fin 3) : Bool := decide (P i 1=1)
private def binaryRule (P : Prof 3 2) := countVote (votes P)

private theorem pivotVote (v : Fin 3 → Bool) (i : Fin 3) (b : Bool)
    (changeVote : countVote (Function.update v i b) ≠ countVote v) :
    v i = decide (countVote v=1) := by
  have h (x y z : Bool) (i : Fin 3) (b : Bool) :
      countVote (Function.update (![x,y,z]) i b) ≠ countVote (![x,y,z]) →
      (![x,y,z]) i = decide (countVote (![x,y,z])=1) := by
    fin_cases i <;> cases x <;> cases y <;> cases z <;> cases b <;> decide
  have hv : v=(![v 0,v 1,v 2]) := by funext j; fin_cases j <;> rfl
  rw [hv] at changeVote ⊢
  exact h _ _ _ i b changeVote

private theorem binaryTop (r : Ball 2) (a b : Fin 2) (ha : decide (r 1=1) = decide (a=1)) :
    ¬r a<r b := by
  have hd : r 0 ≠ r 1 := r.injective.ne (by decide)
  have h1 := (r 1).isLt
  have h0 := (r 0).isLt
  have h2 := (r b).isLt
  fin_cases a
  · have neq : r 1≠1 := by simpa using ha
    have hz : (r 1).val ≠ 1 := fun e => neq (Fin.ext e)
    have hne : (r 0).val ≠ (r 1).val := fun e => hd (Fin.ext e)
    change ¬ (r 0).val < (r b).val
    omega
  · have he : r 1=1 := by simpa using ha
    change ¬r 1<r b
    rw [he]
    change ¬1<(r b).val
    omega

private theorem binarySP : SP binaryRule := by
  intro P i r hc
  let Q := Function.update P i r
  have e : votes Q=Function.update (votes P) i (decide (r 1=1)) := by
    funext j
    by_cases h : j=i
    · subst j; simp [votes,Q]
    · simp [votes,Q,Function.update_of_ne h,h]
  have ne : binaryRule Q≠binaryRule P := fun h => hc.ne (congrArg (P i) h.symm)
  have hv : countVote (Function.update (votes P) i (decide (r 1=1))) ≠ countVote (votes P) := e ▸ ne
  exact binaryTop (P i) _ _ (pivotVote _ _ _ hv) hc

private theorem binaryOnto : Function.Surjective binaryRule := by
  intro a
  fin_cases a
  · exact ⟨fun _ => Equiv.swap 0 1,by decide⟩
  · exact ⟨fun _ => Equiv.refl _,by decide⟩

private theorem binaryFree : ¬∃ d : Fin 3, ∀ (P : Prof 3 2) (a : Fin 2), a≠binaryRule P → P d a<P d (binaryRule P) := by
  rintro ⟨d,hd⟩
  let P : Prof 3 2 := fun i => if i=d then Equiv.swap 0 1 else Equiv.refl _
  have hb : binaryRule P=1 := by fin_cases d <;> decide
  have h := hd P 0 (by rw [hb]; decide)
  rw [hb] at h
  simpa [P] using h

theorem target_bound : GibbardSatterthwaiteMinAlternativesBound (3) := by
  refine ⟨by norm_num,⟨binaryRule,binaryOnto,binarySP,binaryFree⟩,?_⟩
  intro m hm f onto hs
  exact socialChoice hs onto (by exact_mod_cast hm) (.inr rfl)
end SharpBounds

#print axioms SharpBounds.target_bound
