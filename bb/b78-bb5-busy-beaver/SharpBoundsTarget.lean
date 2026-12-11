import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Deterministic 5-state binary Turing machine step (symbol, moveRight, nextState). -/
def tmStep5 (δ : Fin 5 → Bool → Bool × Bool × Option (Fin 5))
    (cfg : Option (Fin 5) × ℤ × (ℤ → Bool)) : Option (Fin 5) × ℤ × (ℤ → Bool) :=
  match cfg.1 with
  | none => cfg
  | some q =>
    let head := cfg.2.1
    let tape := cfg.2.2
    let (w, dir, q') := δ q (tape head)
    let tape' : ℤ → Bool := fun i => if i = head then w else tape i
    let head' : ℤ := if dir then head + 1 else head - 1
    (q', head', tape')

/-- Busy Beaver `BB(5) = 47176870 ≥ C` (bbchallenge 2024). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ (δ : Fin 5 → Bool → Bool × Bool × Option (Fin 5)) (s : ℕ), 1 ≤ s ∧ C ≤ (s : ℝ) ∧ ((tmStep5 δ)^[s - 1] (some (0 : Fin 5), 0, fun _ => false)).1 ≠ none ∧ ((tmStep5 δ)^[s] (some (0 : Fin 5), 0, fun _ => false)).1 = none ∧ ∃ pos : ℤ, ((tmStep5 δ)^[s] (some (0 : Fin 5), 0, fun _ => false)).2.2 pos = true

end SharpBounds

namespace SharpBounds
/- The transition table is that of the Marxen–Buntrock five-state champion.
   The three sweeps implement the run-length calculation analyzed by Michael Buro. -/

private def champion (q : Fin 5) (b : Bool) : Bool × Bool × Option (Fin 5) :=
  match q.val, b with
  | 0, false => (true, true, some 1)
  | 0, true  => (true, false, some 2)
  | 1, false => (true, true, some 2)
  | 1, true  => (true, true, some 1)
  | 2, false => (true, true, some 3)
  | 2, true  => (false, false, some 4)
  | 3, false => (true, false, some 0)
  | 3, true  => (true, false, some 3)
  | 4, false => (true, true, none)
  | 4, true  => (false, false, some 0)
  | _, _ => (false, false, none)

private abbrev Config := Option (Fin 5) × ℤ × (ℤ → Bool)
private def run (s : ℕ) : Config → Config := (tmStep5 champion)^[s]

private theorem run_zero (c : Config) : run 0 c = c := rfl

private theorem run_one (c : Config) : run 1 c = tmStep5 champion c :=
  congrFun (Function.iterate_one (tmStep5 champion)) c

private theorem run_succ_apply (n : ℕ) (c : Config) :
    run (n + 1) c = run n (tmStep5 champion c) :=
  Function.iterate_succ_apply (tmStep5 champion) n c

private theorem run_succ_last (n : ℕ) (c : Config) :
    run (n + 1) c = tmStep5 champion (run n c) :=
  Function.iterate_succ_apply' (tmStep5 champion) n c

private theorem run_add (m n : ℕ) (c : Config) :
    run (m+n) c = run m (run n c) :=
  Function.iterate_add_apply (tmStep5 champion) m n c

private noncomputable def cfg (q : Option (Fin 5)) (h : ℤ) (P : ℤ → Prop) : Config :=
  (q, h, fun i => @decide (P i) (Classical.propDecidable (P i)))

private def setCell (h : ℤ) (b : Bool) (P : ℤ → Prop) (i : ℤ) : Prop :=
  if i = h then b = true else P i

private theorem cfg_eq (q : Option (Fin 5)) (h : ℤ) {P Q : ℤ → Prop}
    (he : ∀ i, P i ↔ Q i) : cfg q h P = cfg q h Q := by
  have hp : P = Q := funext fun i => propext (he i)
  rw [hp]

private theorem step_cfg {q : Fin 5} {h : ℤ} {P : ℤ → Prop} {b w d : Bool}
    {next : Option (Fin 5)} (read : P h ↔ b = true) (transition : champion q b = (w, d, next)) :
    tmStep5 champion (cfg (some q) h P) =
      cfg next (if d then h + 1 else h - 1) (setCell h w P) := by
  have hb : (@decide (P h) (Classical.propDecidable (P h))) = b := by
    cases b <;> simp_all
  unfold cfg
  simp only [tmStep5, hb, transition]
  apply congrArg (fun tape => (next, (if d then h + 1 else h - 1), tape))
  funext i
  by_cases hi : i = h
  · subst i
    cases w <;> simp [setCell]
  · rw [if_neg hi]
    apply decide_eq_decide.mpr
    change P i ↔ (if i = h then w = true else P i)
    rw [if_neg hi]

private theorem write_same {h : ℤ} {P : ℤ → Prop} (hp : P h) : setCell h true P = P := by
  funext i
  by_cases hi : i = h
  · subst i
    simp [setCell, hp]
  · simp [setCell, hi]

private theorem move_B_once {h : ℤ} {P : ℤ → Prop} (hp : P h) :
    tmStep5 champion (cfg (some 1) h P) = cfg (some 1) (h + 1) P := by
  simpa [write_same hp] using
    (step_cfg (q := 1) (h := h) (P := P) (b := true) (w := true) (d := true) (next := some 1)
      (by simp [hp]) rfl)

private theorem move_D_once {h : ℤ} {P : ℤ → Prop} (hp : P h) :
    tmStep5 champion (cfg (some 3) h P) = cfg (some 3) (h - 1) P := by
  simpa [write_same hp] using
    (step_cfg (q := 3) (h := h) (P := P) (b := true) (w := true) (d := false) (next := some 3)
      (by simp [hp]) rfl)

private theorem scan_B {m : ℕ} (h : ℤ) (P : ℤ → Prop)
    (all : ∀ j, h ≤ j → j < h + m → P j) :
    run m (cfg (some 1) h P) = cfg (some 1) (h + m) P := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    rw [run_succ_last]
    rw [ih (by intro j hj hj'; exact all j hj (by omega)), move_B_once (all _ (by omega) (by omega))]
    congr 1
    omega

private theorem scan_D {m : ℕ} (h : ℤ) (P : ℤ → Prop)
    (all : ∀ j, h - m < j → j ≤ h → P j) :
    run m (cfg (some 3) h P) = cfg (some 3) (h - m) P := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    rw [run_succ_last]
    rw [ih (by intro j hj hj'; exact all j (by omega) hj'), move_D_once (all _ (by omega) (by omega))]
    congr 1
    omega

private theorem triplet_A (h : ℤ) (P : ℤ → Prop) (h₀ : P h) (h₁ : P (h-1)) (h₂ : P (h-2)) :
    run 3 (cfg (some 0) h P) =
      cfg (some 0) (h-3) (fun i => P i ∧ i ≠ h-1 ∧ i ≠ h-2) := by
  have s₀ : tmStep5 champion (cfg (some 0) h P) = cfg (some 2) (h-1) P := by
    simpa [write_same h₀] using
      (step_cfg (q := 0) (h := h) (P := P) (b := true) (w := true) (d := false)
        (next := some 2) (by simp [h₀]) rfl)
  have s₁ : tmStep5 champion (cfg (some 2) (h-1) P) =
      cfg (some 4) (h-2) (setCell (h-1) false P) := by
    simpa [show h - 1 - 1 = h - 2 by omega] using
      (step_cfg (q := 2) (h := h-1) (P := P) (b := true) (w := false) (d := false)
        (next := some 4) (by simp [h₁]) rfl)
  have hr : setCell (h-1) false P (h-2) := by
    simpa [setCell, show h-2 ≠ h-1 by omega] using h₂
  have s₂ : tmStep5 champion (cfg (some 4) (h-2) (setCell (h-1) false P)) =
      cfg (some 0) (h-3) (setCell (h-2) false (setCell (h-1) false P)) := by
    simpa [show h - 2 - 1 = h - 3 by omega] using
      (step_cfg (q := 4) (h := h-2) (P := setCell (h-1) false P) (b := true) (w := false)
        (d := false) (next := some 0) (by simp [hr]) rfl)
  change (tmStep5 champion)^[3] _ = _
  rw [show (3 : ℕ) = 2 + 1 by rfl, Function.iterate_succ_apply, s₀,
    show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply, s₁,
    Function.iterate_one, s₂]
  apply cfg_eq
  intro i
  simp only [setCell]
  split_ifs <;> simp_all

private theorem scan_A {k : ℕ} (h : ℤ) (P : ℤ → Prop)
    (all : ∀ j, h - 3 * k < j → j ≤ h → P j) :
    run (3*k) (cfg (some 0) h P) =
      cfg (some 0) (h - 3*k) (fun j => P j ∧ (j ≤ h - 3*k ∨ h < j ∨ (h-j) % 3 = 0)) := by
  induction k with
  | zero =>
    simp only [run_zero, Nat.cast_zero, mul_zero, sub_zero]
    apply cfg_eq
    intro j
    exact ⟨fun hp => ⟨hp, by omega⟩, And.left⟩
  | succ k ih =>
    rw [show 3*(k+1) = 3+3*k by omega, run_add]
    rw [ih (by intro j hj hj'; exact all j (by omega) hj')]
    rw [triplet_A]
    · have he : h - 3*(k:ℤ) - 3 = h - 3*(k.succ:ℤ) := by omega
      rw [he]
      apply cfg_eq
      intro j
      constructor
      · rintro ⟨⟨hp, hmod⟩, hfirst, hsecond⟩
        exact ⟨hp, by omega⟩
      · rintro ⟨hp, hmod⟩
        exact ⟨⟨hp, by omega⟩, by omega, by omega⟩
    all_goals exact ⟨all _ (by omega) (by omega), Or.inl (by omega)⟩

private def span (l r i : ℤ) : Prop := l ≤ i ∧ i ≤ r

private def tail (anchor n i : ℤ) : Prop :=
  (anchor < i ∧ i ≤ anchor + 3*n ∧ (i-anchor) % 3 = 0) ∨ i = anchor + 3*n + 1

private def blocks (h : ℤ) (m n : ℕ) (i : ℤ) : Prop :=
  span (h+1) (h+m) i ∨ tail (h+m) n i

private noncomputable def g (h : ℤ) (x : ℕ) : Config :=
  cfg (some 0) h (span (h+1) (h+x))

private noncomputable def C (h : ℤ) (m n : ℕ) : Config :=
  cfg (some 0) h (blocks h m n)

private theorem noBlocks (h : ℤ) (m : ℕ) : C h m 0 = g h (m+1) := by
  unfold C g
  apply cfg_eq
  intro i
  simp only [blocks, span, tail, Nat.cast_zero, mul_zero, add_zero, Nat.cast_succ]
  omega

private theorem fixedStep {q : Fin 5} {h h' : ℤ} {P Q : ℤ → Prop} {b w d : Bool}
    {n : Option (Fin 5)} (transition : champion q b = (w, d, n))
    (read : P h ↔ b = true) (move : (if d then h+1 else h-1) = h')
    (write : ∀ i, setCell h w P i ↔ Q i) :
    tmStep5 champion (cfg (some q) h P) = cfg n h' Q := by
  rw [step_cfg read transition, move]
  exact cfg_eq _ _ write

private theorem run_compose {m n : ℕ} {initial middle final : Config}
    (h₁ : run m initial = middle) (h₂ : run n middle = final) :
    run (m+n) initial = final := by
  rw [Nat.add_comm, run_add, h₁, h₂]

private theorem step_run {c c' : Config} (h : tmStep5 champion c = c') : run 1 c = c' :=
  (run_one c).trans h

private theorem extendRight {q : Fin 5} {r : Option (Fin 5)} {d : Bool}
    (transition : champion q false = (true, d, r)) {l u : ℤ} (hlu : l ≤ u+1) :
    tmStep5 champion (cfg (some q) (u+1) (span l u)) =
      cfg r (if d then u+2 else u) (span l (u+1)) := by
  apply fixedStep transition
  · simp [span] <;> omega
  · cases d <;> simp <;> omega
  · intro i
    simp only [setCell, span]
    split_ifs <;> (try simp_all) <;> omega

private theorem expand_g (h : ℤ) (x : ℕ) :
    run (x+4) (g h x) = cfg (some 0) (h+x+2) (span h (h+x+3)) := by
  unfold g
  rw [show x+4 = (x+3)+1 by omega, run_succ_apply]
  have hA : tmStep5 champion (cfg (some 0) h (span (h+1) (h+x))) =
      cfg (some 1) (h+1) (span h (h+x)) := by
    apply fixedStep (q := 0) (b := false) (w := true) (d := true) rfl
    · simp [span]
    · rfl
    · intro i
      simp only [setCell, span]
      split_ifs <;> (try simp_all) <;> omega
  have hB := scan_B (m := x) (h+1) (span h (h+x)) (by intro i hi₁ hi₂; unfold span; omega)
  rw [hA, show x+3=3+x by omega, run_add, hB]
  rw [show h+1+(x:ℤ)=h+(x:ℤ)+1 by omega]
  have h₁ := extendRight (q := 1) (r := some 2) (d := true) rfl (l := h) (u := h+x) (by omega)
  have h₂ := extendRight (q := 2) (r := some 3) (d := true) rfl (l := h) (u := h+x+1) (by omega)
  have h₃ := extendRight (q := 3) (r := some 0) (d := false) rfl (l := h) (u := h+x+2) (by omega)
  simp at h₁ h₂ h₃
  rw [show (3:ℕ) = 2+1 by rfl, run_succ_apply, h₁, show (2:ℕ) = 1+1 by rfl, run_succ_apply]
  rw [show h+(x:ℤ)+2 = h+(x:ℤ)+1+1 by omega, h₂]
  rw [run_one, show h+(x:ℤ)+1+2 = h+(x:ℤ)+2+1 by omega,
    show h+(x:ℤ)+1+1 = h+(x:ℤ)+2 by omega, h₃,
    show h+(x:ℤ)+2+1 = h+(x:ℤ)+3 by omega]

private theorem form_blocks (h : ℤ) (k r : ℕ) :
    run (6*k+r+7) (g h (3*k+r)) =
      cfg (some 0) (h+r-1) (blocks (h-1) r (k+1)) := by
  have hfirst := expand_g h (3*k+r)
  have hsecond :=
    scan_A (k := k+1) (h+(3*k+r:ℕ)+2) (span h (h+(3*k+r:ℕ)+3)) (by
      intro j hj hju
      unfold span
      omega)
  have both := run_compose hfirst hsecond
  rw [show (3*k+r+4)+3*(k+1) = 6*k+r+7 by omega] at both
  refine both.trans ?_
  rw [show h+(↑(3*k+r):ℤ)+2-3*(↑(k+1):ℤ) = h+r-1 by omega]
  apply cfg_eq
  intro i
  simp only [span, blocks, tail]
  omega

private def widened (h : ℤ) (m n : ℕ) (extra : ℤ) (i : ℤ) : Prop :=
  span h (h+m+extra) i ∨ tail (h+m) (n+1) i

private theorem absorb_block (h : ℤ) (m n : ℕ) :
    run (2*m+8) (C h m (n+1)) = C (h-2) (m+5) n := by
  unfold C
  have h₁ : tmStep5 champion (cfg (some 0) h (blocks h m (n+1))) =
      cfg (some 1) (h+1) (widened h m n 0) := by
    apply fixedStep (q := 0) (b := false) (w := true) (d := true) rfl
    · simp only [blocks, span, tail, Bool.false_eq_true, iff_false]
      omega
    · rfl
    · intro i
      simp only [setCell, widened, blocks, span, tail]
      split_ifs <;> (try simp_all) <;> omega
  have h₂ := scan_B (m := m) (h+1) (widened h m n 0)
    (by intro i hi hi'; left; unfold span; omega)
  have h₃ : tmStep5 champion (cfg (some 1) (h+m+1) (widened h m n 0)) =
      cfg (some 2) (h+m+2) (widened h m n 1) := by
    apply fixedStep (q := 1) (b := false) (w := true) (d := true) rfl
    · simp only [widened, span, tail, Bool.false_eq_true, iff_false]
      omega
    · simp <;> omega
    · intro i
      simp only [setCell, widened, span, tail]
      split_ifs <;> (try simp_all) <;> omega
  have h₄ : tmStep5 champion (cfg (some 2) (h+m+2) (widened h m n 1)) =
      cfg (some 3) (h+m+3) (widened h m n 3) := by
    apply fixedStep (q := 2) (b := false) (w := true) (d := true) rfl
    · simp only [widened, span, tail, Bool.false_eq_true, iff_false]
      omega
    · simp <;> omega
    · intro i
      simp only [setCell, widened, span, tail]
      split_ifs <;> (try simp_all) <;> omega
  have h₅ := scan_D (m := m+4) (h+m+3) (widened h m n 3)
    (by intro i hi hi'; left; unfold span; omega)
  have h₆ : tmStep5 champion (cfg (some 3) (h-1) (widened h m n 3)) =
      cfg (some 0) (h-2) (blocks (h-2) (m+5) n) := by
    apply fixedStep (q := 3) (b := false) (w := true) (d := false) rfl
    · simp only [widened, span, tail, Bool.false_eq_true, iff_false]
      omega
    · simp <;> omega
    · intro i
      simp only [setCell, widened, blocks, span, tail]
      split_ifs <;> (try simp_all) <;> omega
  rw [show h+1+(m:ℤ)=h+m+1 by omega] at h₂
  rw [show h+(m:ℤ)+3-(↑(m+4):ℤ)=h-1 by omega] at h₅
  have combine := run_compose (run_compose (run_compose (run_compose
    (run_compose (step_run h₁) h₂) (step_run h₃)) (step_run h₄)) h₅) (step_run h₆)
  simpa only [show 1+m+1+1+(m+4)+1=2*m+8 by omega] using combine

private def drainCost (m n : ℕ) : ℕ := 2*m*n+5*n^2+3*n

private theorem drain_blocks (h : ℤ) (m n : ℕ) :
    run (drainCost m n) (C h m n) = C (h-2*n) (m+5*n) 0 := by
  induction n generalizing h m with
  | zero => simp [drainCost, run, Function.iterate_zero_apply]
  | succ n ih =>
    have he : drainCost m (n+1) = (2*m+8)+drainCost (m+5) n := by unfold drainCost; ring
    have hm := run_compose (absorb_block h m n) (ih (h-2) (m+5))
    rw [← he, show h-2-2*(n:ℤ)=h-2*(↑(n+1):ℤ) by omega, show m+5+5*n=m+5*(n+1) by omega] at hm
    exact hm

private theorem mend_one (h : ℤ) (n : ℕ) :
    run 5 (cfg (some 0) (h+1) (blocks h 1 n)) = C (h-2) 3 n := by
  have h₁ : tmStep5 champion (cfg (some 0) (h+1) (blocks h 1 n)) =
      cfg (some 2) h (blocks h 1 n) := by
    have hr : blocks h 1 n (h+1) := Or.inl (by simp [span])
    simpa [write_same hr] using
      (step_cfg (q := 0) (h := h+1) (P := blocks h 1 n) (b := true) (w := true)
        (d := false) (next := some 2) (by simp [hr]) rfl)
  let P : ℤ → Prop := fun i => span h (h+1) i ∨ tail (h+1) n i
  have h₂ : tmStep5 champion (cfg (some 2) h (blocks h 1 n)) = cfg (some 3) (h+1) P := by
    apply fixedStep (q := 2) (b := false) (w := true) (d := true) rfl
    · simp [blocks, span, tail]; omega
    · rfl
    · intro i
      simp only [P, setCell, blocks, span, tail, Nat.cast_one]
      split_ifs <;> (try simp_all) <;> omega
  have h₃ := scan_D (m := 2) (h+1) P (by
    intro i hi hi'
    left
    unfold span
    omega)
  rw [show h+1-(↑(2:ℕ):ℤ)=h-1 by omega] at h₃
  have h₄ : tmStep5 champion (cfg (some 3) (h-1) P) = C (h-2) 3 n := by
    unfold C
    apply fixedStep (q := 3) (b := false) (w := true) (d := false) rfl
    · simp [P, span, tail]; omega
    · simp <;> omega
    · intro i
      simp only [P, setCell, blocks, span, tail]
      split_ifs <;> (try simp_all) <;> omega
  exact run_compose (run_compose (run_compose (step_run h₁) (step_run h₂)) h₃) (step_run h₄)

private theorem macro_zero (h : ℤ) (k : ℕ) :
    run (5*k^2+19*k+15) (g h (3*k)) = g (h-2*k-3) (5*k+6) := by
  have h₁ : run (6*k+7) (g h (3*k)) = C (h-1) 0 (k+1) := by
    simpa only [C, add_zero, Nat.cast_zero] using form_blocks h k 0
  have hh := run_compose h₁ (drain_blocks (h-1) 0 (k+1))
  rw [show 6*k+7+drainCost 0 (k+1) = 5*k^2+19*k+15 by unfold drainCost; ring,
    noBlocks,
    show h-1-2*(↑(k+1):ℤ) = h-2*k-3 by omega,
    show 0+5*(k+1)+1 = 5*k+6 by omega] at hh
  exact hh

private theorem macro_one (h : ℤ) (k : ℕ) :
    run (5*k^2+25*k+27) (g h (3*k+1)) = g (h-2*k-5) (5*k+9) := by
  have h₁ := form_blocks h k 1
  rw [show h+(↑(1:ℕ):ℤ)-1=h-1+1 by omega] at h₁
  have hh := run_compose (run_compose h₁ (mend_one (h-1) (k+1)))
    (drain_blocks (h-1-2) 3 (k+1))
  rw [show 6*k+1+7+5+drainCost 3 (k+1) = 5*k^2+25*k+27 by unfold drainCost; ring,
    noBlocks,
    show h-1-2-2*(↑(k+1):ℤ)=h-2*k-5 by omega,
    show 3+5*(k+1)+1=5*k+9 by omega] at hh
  exact hh

private def beforeStop (h : ℤ) (k : ℕ) (i : ℤ) : Prop :=
  i=h+1 ∨ tail (h+1) (k+1) i

private theorem prepare_stop (h : ℤ) (k : ℕ) :
    run (6*k+11) (g h (3*k+2)) = cfg (some 4) (h-1) (beforeStop h k) := by
  have h₁ := form_blocks h k 2
  rw [show h+(↑(2:ℕ):ℤ)-1 = h+1 by omega] at h₁
  have h₂ : tmStep5 champion (cfg (some 0) (h+1) (blocks (h-1) 2 (k+1))) =
      cfg (some 2) h (blocks (h-1) 2 (k+1)) := by
    have hr : blocks (h-1) 2 (k+1) (h+1) := Or.inl (by unfold span; omega)
    simpa [write_same hr] using
      (step_cfg (q := 0) (h := h+1) (P := blocks (h-1) 2 (k+1)) (b := true) (w := true)
        (d := false) (next := some 2) (by simp [hr]) rfl)
  have h₃ : tmStep5 champion (cfg (some 2) h (blocks (h-1) 2 (k+1))) =
      cfg (some 4) (h-1) (beforeStop h k) := by
    apply fixedStep (q := 2) (b := true) (w := false) (d := false) rfl
    · simp only [Bool.true_eq, iff_true, blocks, span]
      omega
    · rfl
    · intro i
      simp only [setCell, blocks, span, tail, beforeStop]
      split_ifs <;> (try simp_all) <;> omega
  have hh := run_compose (run_compose h₁ (step_run h₂)) (step_run h₃)
  simpa only [show 6*k+2+7+1+1=6*k+11 by omega] using hh

private theorem machine_halts (h : ℤ) (k : ℕ) :
    tmStep5 champion (cfg (some 4) (h-1) (beforeStop h k)) =
      cfg none h (setCell (h-1) true (beforeStop h k)) := by
  rw [step_cfg (q := 4) (b := false) (w := true) (d := true) (next := none)
    (by simp only [beforeStop, tail, Bool.false_eq_true, iff_false]; omega) rfl]
  simp


private theorem prehalt :
    run 47176869 (g 0 0) = cfg (some 4) (-12243) (beforeStop (-12242) 4094) := by
  have start : run 0 (g 0 0) = g 0 0 := run_zero _
  have at15 : run 15 (g 0 0) = g (-3) 6 := by
    have segment := macro_zero (0) 0
    norm_num at segment
    have total := run_compose start segment
    norm_num at total
    exact total
  have at88 : run 88 (g 0 0) = g (-10) 16 := by
    have segment := macro_zero (-3) 2
    norm_num at segment
    have total := run_compose at15 segment
    norm_num at total
    exact total
  have at365 : run 365 (g 0 0) = g (-25) 34 := by
    have segment := macro_one (-10) 5
    norm_num at segment
    have total := run_compose at88 segment
    norm_num at total
    exact total
  have at1272 : run 1272 (g 0 0) = g (-52) 64 := by
    have segment := macro_one (-25) 11
    norm_num at segment
    have total := run_compose at365 segment
    norm_num at total
    exact total
  have at4029 : run 4029 (g 0 0) = g (-99) 114 := by
    have segment := macro_one (-52) 21
    norm_num at segment
    have total := run_compose at1272 segment
    norm_num at total
    exact total
  have at11986 : run 11986 (g 0 0) = g (-178) 196 := by
    have segment := macro_zero (-99) 38
    norm_num at segment
    have total := run_compose at4029 segment
    norm_num at total
    exact total
  have at34763 : run 34763 (g 0 0) = g (-313) 334 := by
    have segment := macro_one (-178) 65
    norm_num at segment
    have total := run_compose at11986 segment
    norm_num at total
    exact total
  have at99170 : run 99170 (g 0 0) = g (-540) 564 := by
    have segment := macro_one (-313) 111
    norm_num at segment
    have total := run_compose at34763 segment
    norm_num at total
    exact total
  have at279477 : run 279477 (g 0 0) = g (-919) 946 := by
    have segment := macro_zero (-540) 188
    norm_num at segment
    have total := run_compose at99170 segment
    norm_num at total
    exact total
  have at783504 : run 783504 (g 0 0) = g (-1554) 1584 := by
    have segment := macro_one (-919) 315
    norm_num at segment
    have total := run_compose at279477 segment
    norm_num at total
    exact total
  have at2187471 : run 2187471 (g 0 0) = g (-2613) 2646 := by
    have segment := macro_zero (-1554) 528
    norm_num at segment
    have total := run_compose at783504 segment
    norm_num at total
    exact total
  have at6093864 : run 6093864 (g 0 0) = g (-4380) 4416 := by
    have segment := macro_zero (-2613) 882
    norm_num at segment
    have total := run_compose at2187471 segment
    norm_num at total
    exact total
  have at16955767 : run 16955767 (g 0 0) = g (-7327) 7366 := by
    have segment := macro_zero (-4380) 1472
    norm_num at segment
    have total := run_compose at6093864 segment
    norm_num at total
    exact total
  have at47152294 : run 47152294 (g 0 0) = g (-12242) 12284 := by
    have segment := macro_one (-7327) 2455
    norm_num at segment
    have total := run_compose at16955767 segment
    norm_num at total
    exact total
  have segment := prepare_stop (-12242) 4094
  norm_num at segment
  have total := run_compose at47152294 segment
  norm_num at total
  exact total

private theorem halt :
    run 47176870 (g 0 0) = cfg none (-12242) (setCell (-12243) true (beforeStop (-12242) 4094)) := by
  rw [show (47176870 : ℕ) = 47176869+1 by rfl, run_succ_last, prehalt]
  simpa using machine_halts (-12242) 4094

private theorem blank : ((some (0 : Fin 5), 0, fun _ : ℤ => false) : Config) = g 0 0 := by
  unfold g cfg
  apply congrArg (fun tape => (some (0 : Fin 5), (0 : ℤ), tape))
  funext i
  symm
  have hi : ¬ span 1 0 i := by unfold span; omega
  simp [hi]

private theorem certify {bound : ℝ} {steps : ℕ} {pos : ℤ} {prior stopped : Config}
    (positive : 1 ≤ steps) (le_steps : bound ≤ (steps : ℝ))
    (hprior : run (steps-1) (g 0 0) = prior) (hstop : run steps (g 0 0) = stopped)
    (neq : prior.1 ≠ none) (eq : stopped.1 = none) (written : stopped.2.2 pos = true) :
    target_pred bound := by
  have previous := (congrArg (run (steps-1)) blank).trans hprior
  have finished := (congrArg (run steps) blank).trans hstop
  refine ⟨champion, steps, positive, le_steps, ?_, ?_, ⟨pos, ?_⟩⟩
  · exact fun h => neq ((congrArg Prod.fst previous).symm.trans h)
  · exact (congrArg Prod.fst finished).trans eq
  · exact (congrArg (fun c : Config => c.2.2 pos) finished).trans written

theorem target_bound : target_pred (47176870 : ℝ) := by
  exact certify (steps := 47176870) (pos := -12243) (by norm_num) (by norm_num) prehalt halt
    (by simp [cfg]) rfl (by simp [cfg, setCell])

end SharpBounds

#print axioms SharpBounds.target_bound
