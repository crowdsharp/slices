import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bu/b65-busy-beaver-bb5-47m/ (exclude .lake/) -/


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

/-- Busy Beaver `BB(5) = 47,176,870` benchmark (`C = 47176870`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ (δ : Fin 5 → Bool → Bool × Bool × Option (Fin 5)) (s : ℕ), 1 ≤ s ∧ C ≤ (s : ℝ) ∧ ((tmStep5 δ)^[s - 1] (some (0 : Fin 5), 0, fun _ => false)).1 ≠ none ∧ ((tmStep5 δ)^[s] (some (0 : Fin 5), 0, fun _ => false)).1 = none

/-- Marxen–Buntrock 5-state machine, with the states A through E in order. -/
def stepChampion (q : Fin 5) (symbol : Bool) : Bool × Bool × Option (Fin 5) :=
  match q.val, symbol with
  | 0, false => (true, true, some 1)
  | 0, true => (true, false, some 2)
  | 1, false => (true, true, some 2)
  | 1, true => (true, true, some 1)
  | 2, false => (true, true, some 3)
  | 2, true => (false, false, some 4)
  | 3, false => (true, false, some 0)
  | 3, true => (true, false, some 3)
  | _, false => (true, true, none)
  | _, true => (false, false, some 0)

abbrev MachineConfig := Option (Fin 5) × ℤ × (ℤ → Bool)

private theorem write_same {t : ℤ → Bool} {j : ℤ} {b : Bool} (h : t j = b) :
    (fun i => if i = j then b else t i) = t := by
  funext i
  by_cases hi : i = j
  · rw [ite_eq_left hi, hi, h]
  · exact ite_eq_right hi

private theorem champion_B_one (t : ℤ → Bool) (p : ℤ) (h : t p = true) :
    tmStep5 stepChampion ((some 1, p, t) : MachineConfig) = (some 1, p+1,t) := by
  simp only [tmStep5, h, stepChampion]
  exact congrArg (fun tape => (some (1 : Fin 5), p+1,tape)) (write_same h)

private theorem champion_D_one (t : ℤ → Bool) (p : ℤ) (h : t p = true) :
    tmStep5 stepChampion ((some 3, p, t) : MachineConfig) = (some 3, p-1,t) := by
  simp only [tmStep5, h, stepChampion]
  exact congrArg (fun tape => (some (3 : Fin 5), p-1,tape)) (write_same h)

/-- State B sweeps right along a block of ones, leaving the tape unchanged. -/
theorem champion_sweep_right (k : ℕ) (t : ℤ → Bool) (p : ℤ)
    (ones : ∀ j : ℤ, p ≤ j → j < p+k → t j = true) :
    (tmStep5 stepChampion)^[k] ((some 1,p,t) : MachineConfig) = (some 1,p+k,t) := by
  induction k with
  | zero => simp only [Function.iterate_zero_apply, Nat.cast_zero, add_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (fun j hj hk => ones j hj (by omega))]
    rw [champion_B_one _ _ (ones _ (by omega) (by omega))]
    congr 2 <;> omega

/-- State D sweeps left along a block of ones, leaving the tape unchanged. -/
theorem champion_sweep_left (k : ℕ) (t : ℤ → Bool) (p : ℤ)
    (ones : ∀ j : ℤ, p-k < j → j ≤ p → t j = true) :
    (tmStep5 stepChampion)^[k] ((some 3,p,t) : MachineConfig) = (some 3,p-k,t) := by
  induction k with
  | zero => simp only [Function.iterate_zero_apply, Nat.cast_zero, sub_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (fun j hj hk => ones j (by omega) hk)]
    rw [champion_D_one _ _ (ones _ (by omega) (by omega))]
    congr 2 <;> omega


private def eraseCell (t : ℤ → Bool) (p : ℤ) : ℤ → Bool :=
  fun i => if i = p then false else t i

private theorem champion_A_one (t : ℤ → Bool) (p : ℤ) (h : t p = true) :
    tmStep5 stepChampion ((some 0, p, t) : MachineConfig) = (some 2, p-1,t) := by
  simp only [tmStep5, h, stepChampion]
  exact congrArg (fun tape => (some (2 : Fin 5), p-1,tape)) (write_same h)

private theorem champion_C_one (t : ℤ → Bool) (p : ℤ) (h : t p = true) :
    tmStep5 stepChampion ((some 2, p, t) : MachineConfig) = (some 4, p-1,eraseCell t p) := by
  simp only [tmStep5, h, stepChampion]
  rfl

private theorem champion_E_one (t : ℤ → Bool) (p : ℤ) (h : t p = true) :
    tmStep5 stepChampion ((some 4, p, t) : MachineConfig) = (some 0, p-1,eraseCell t p) := by
  simp only [tmStep5, h, stepChampion]
  rfl

private theorem champion_triple (t : ℤ → Bool) (p : ℤ)
    (h0 : t p = true) (h1 : t (p-1) = true) (h2 : t (p-2) = true) :
    (tmStep5 stepChampion)^[3] ((some 0,p,t) : MachineConfig) =
      (some 0,p-3,eraseCell (eraseCell t (p-1)) (p-2)) := by
  have hh : eraseCell t (p-1) (p-1-1) = true := by
    unfold eraseCell
    rw [ite_eq_right (by omega)]
    convert h2 using 2 <;> omega
  rw [show (3:ℕ) = (2:ℕ).succ from rfl, Function.iterate_succ_apply, champion_A_one _ _ h0]
  rw [show (2:ℕ) = (1:ℕ).succ from rfl, Function.iterate_succ_apply, champion_C_one _ _ h1]
  rw [Function.iterate_one, champion_E_one _ _ hh]
  rw [show p-1-1 = p-2 by omega, show p-2-1=p-3 by omega]

private def markTriples (t : ℤ → Bool) (p : ℤ) (k : ℕ) : ℤ → Bool :=
  fun i => if p - 3*(k:ℤ) < i ∧ i ≤ p then decide ((p-i) % 3 = 0) else t i

/-- State A removes two ones per triple while scanning left, leaving every third one. -/
theorem champion_sweep_triples (k : ℕ) (t : ℤ → Bool) (p : ℤ)
    (ones : ∀ j : ℤ, p - 3*(k:ℤ) < j → j ≤ p → t j = true) :
    (tmStep5 stepChampion)^[3*k] ((some 0,p,t) : MachineConfig) =
      (some 0,p-3*(k:ℤ),markTriples t p k) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Function.iterate_zero_apply, Nat.cast_zero, mul_zero, sub_zero]
    congr 2
    funext j
    exact (ite_eq_right (by omega : ¬ (p-3*(↑(0:ℕ):ℤ) < j ∧ j ≤ p))).symm
  | succ k ih =>
    rw [show 3*(k+1) = 3+3*k by omega, Function.iterate_add_apply,
      ih (fun j hj hk => ones j (by omega) hk)]
    have hfront (j : ℤ) (hj : p-3*(k:ℤ)-2 ≤ j) (hj' : j ≤ p-3*(k:ℤ)) :
        markTriples t p k j = true := by
      unfold markTriples
      rw [ite_eq_right (by omega)]
      exact ones j (by omega) (by omega)
    rw [champion_triple _ _ (hfront _ (by omega) (by omega))
      (hfront _ (by omega) (by omega)) (hfront _ (by omega) (by omega))]
    congr 2
    · omega
    · funext j

      change (if j = p-3*(k:ℤ)-2 then false else
        if j = p-3*(k:ℤ)-1 then false else
        if p-3*(k:ℤ) < j ∧ j ≤ p then decide ((p-j)%3=0) else t j) =
          (if p-3*((k+1:ℕ):ℤ) < j ∧ j ≤ p then decide ((p-j)%3=0) else t j)
      by_cases h2 : j = p-3*(k:ℤ)-2
      · rw [ite_eq_left h2, ite_eq_left (by omega : p-3*((k+1:ℕ):ℤ) < j ∧ j ≤ p)]
        exact (decide_eq_false (by omega : ¬ ((p-j)%3=0))).symm
      rw [ite_eq_right h2]
      by_cases h1 : j = p-3*(k:ℤ)-1
      · rw [ite_eq_left h1, ite_eq_left (by omega : p-3*((k+1:ℕ):ℤ) < j ∧ j ≤ p)]
        exact (decide_eq_false (by omega : ¬ ((p-j)%3=0))).symm
      rw [ite_eq_right h1]
      by_cases ho : p-3*(k:ℤ) < j ∧ j ≤ p
      · rw [ite_eq_left ho, ite_eq_left (by omega : p-3*((k+1:ℕ):ℤ) < j ∧ j ≤ p)]
      rw [ite_eq_right ho]
      by_cases hn : p-3*((k+1:ℕ):ℤ) < j ∧ j ≤ p
      · rw [ite_eq_left hn, ones _ hn.1 hn.2]
        exact (decide_eq_true (by omega : (p-j)%3=0)).symm
      · rw [ite_eq_right hn]



private def writeOne (t : ℤ → Bool) (p : ℤ) : ℤ → Bool :=
  fun j => if j = p then true else t j

private theorem champion_A_zero (t : ℤ → Bool) (p : ℤ) (h : t p = false) :
    tmStep5 stepChampion ((some 0,p,t) : MachineConfig) = (some 1,p+1,writeOne t p) := by
  simp only [tmStep5, h, stepChampion]
  rfl

private theorem champion_B_zero (t : ℤ → Bool) (p : ℤ) (h : t p = false) :
    tmStep5 stepChampion ((some 1,p,t) : MachineConfig) = (some 2,p+1,writeOne t p) := by
  simp only [tmStep5, h, stepChampion]
  rfl

private theorem champion_C_zero (t : ℤ → Bool) (p : ℤ) (h : t p = false) :
    tmStep5 stepChampion ((some 2,p,t) : MachineConfig) = (some 3,p+1,writeOne t p) := by
  simp only [tmStep5, h, stepChampion]
  rfl

private theorem champion_D_zero (t : ℤ → Bool) (p : ℤ) (h : t p = false) :
    tmStep5 stepChampion ((some 3,p,t) : MachineConfig) = (some 0,p-1,writeOne t p) := by
  simp only [tmStep5, h, stepChampion]
  rfl

private def blockTape (p : ℤ) (m n : ℕ) (j : ℤ) : Bool :=
  decide ((p < j ∧ j ≤ p+m) ∨
    (p+m < j ∧ j ≤ p+m+3*(n:ℤ) ∧ (j-(p+m))%3 = 0) ∨ j = p+m+3*(n:ℤ)+1)

private def blockCfg (p : ℤ) (m n : ℕ) : MachineConfig :=
  (some 0, p, blockTape p m n)

private theorem block_step (p : ℤ) (m n : ℕ) :
    (tmStep5 stepChampion)^[2*m+8] (blockCfg p m (n+1)) = blockCfg (p-2) (m+5) n := by
  let tape := blockTape p m (n+1)
  let t0 := writeOne tape p
  let t1 := writeOne t0 (p+1+m)
  let t2 := writeOne t1 (p+1+m+1)
  have ha : tape p = false := by dsimp [tape,blockTape]; exact decide_eq_false (by omega)
  have hb : t0 (p+1+m) = false := by
    dsimp [t0,tape,writeOne,blockTape]
    rw [ite_eq_right (by omega)]
    exact decide_eq_false (by omega)
  have hc : t1 (p+1+m+1) = false := by
    dsimp [t1,t0,tape,writeOne,blockTape]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact decide_eq_false (by omega)
  have hr (j : ℤ) (h1 : p+1 ≤ j) (h2 : j < p+1+m) : t0 j = true := by
    dsimp [t0,tape,writeOne,blockTape]
    rw [ite_eq_right (by omega)]
    exact decide_eq_true (by omega)
  have hl (j : ℤ) (h1 : p+1+m+1+1-(m+4 : ℕ) < j) (h2 : j ≤ p+1+m+1+1) :
      t2 j = true := by
    dsimp [t2,t1,t0,tape,writeOne,blockTape]
    split_ifs <;> first | rfl | exact decide_eq_true (by omega)
  have hd : t2 (p+1+m+1+1 - (m+4 : ℕ)) = false := by
    dsimp [t2,t1,t0,tape,writeOne,blockTape]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    exact decide_eq_false (by omega)
  have steps : 2*m+8 = 1 + ((m+4) + (1 + (1 + (m + 1)))) := by omega
  change (tmStep5 stepChampion)^[2*m+8] (some 0,p,tape) = _
  rw [steps, Function.iterate_add_apply _ 1 ((m+4)+(1+(1+(m+1)))),
    Function.iterate_add_apply _ (m+4) (1+(1+(m+1))),
    Function.iterate_add_apply _ 1 (1+(m+1)),
    Function.iterate_add_apply _ 1 (m+1),
    Function.iterate_add_apply _ m 1]
  simp only [Function.iterate_one]
  rw [champion_A_zero _ _ ha, champion_sweep_right _ _ _ hr, champion_B_zero _ _ hb,
    champion_C_zero _ _ hc, champion_sweep_left _ _ _ hl, champion_D_zero _ _ hd]
  change (some (0:Fin 5),p+1+m+1+1-(m+4:ℕ)-1,
    writeOne t2 (p+1+m+1+1-(m+4:ℕ))) = (some 0,p-2,blockTape (p-2) (m+5) n)
  congr 2
  · omega
  · funext j
    dsimp [t2,t1,t0,tape,writeOne,blockTape]
    split_ifs <;> try rfl
    all_goals first
    | apply (decide_eq_true (by omega)).symm
    | apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega


private theorem block_finish (p : ℤ) (m n : ℕ) :
    (tmStep5 stepChampion)^[n*(2*m+3+5*n)] (blockCfg p m n) =
      blockCfg (p-2*(n:ℤ)) (m+5*n) 0 := by
  induction n generalizing p m with
  | zero => simp only [Nat.zero_mul, Function.iterate_zero_apply, Nat.cast_zero, mul_zero,
      sub_zero, Nat.mul_zero, Nat.add_zero]
  | succ n ih =>
    rw [show (n+1)*(2*m+3+5*(n+1)) = n*(2*(m+5)+3+5*n)+(2*m+8) by ring,
      Function.iterate_add_apply, block_step, ih]
    congr 1 <;> omega

private def runTape (p : ℤ) (m : ℕ) (j : ℤ) : Bool :=
  decide (p < j ∧ j ≤ p+m)

private def runCfg (p : ℤ) (m : ℕ) : MachineConfig := (some 0,p,runTape p m)

private theorem block_zero (p : ℤ) (m : ℕ) : blockCfg p m 0 = runCfg p (m+1) := by
  unfold blockCfg runCfg
  congr 2
  funext j
  unfold blockTape runTape
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem run_extend (p : ℤ) (m : ℕ) :
    (tmStep5 stepChampion)^[m+4] (runCfg p m) =
      (some 0,p+m+2,runTape (p-1) (m+4)) := by
  let tape := runTape p m
  let t0 := writeOne tape p
  let t1 := writeOne t0 (p+1+m)
  let t2 := writeOne t1 (p+1+m+1)
  have ha : tape p = false := by dsimp [tape,runTape]; exact decide_eq_false (by omega)
  have hb : t0 (p+1+m) = false := by
    dsimp [t0,tape,writeOne,runTape]
    rw [ite_eq_right (by omega)]
    exact decide_eq_false (by omega)
  have hc : t1 (p+1+m+1) = false := by
    dsimp [t1,t0,tape,writeOne,runTape]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact decide_eq_false (by omega)
  have hd : t2 (p+1+m+1+1) = false := by
    dsimp [t2,t1,t0,tape,writeOne,runTape]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact decide_eq_false (by omega)
  have hr (j : ℤ) (h1 : p+1 ≤ j) (h2 : j < p+1+m) : t0 j = true := by
    dsimp [t0,tape,writeOne,runTape]
    rw [ite_eq_right (by omega)]
    exact decide_eq_true (by omega)
  change (tmStep5 stepChampion)^[m+4] (some 0,p,tape) = _
  rw [show m+4 = 1+(1+(1+(m+1))) by omega, Function.iterate_add_apply _ 1 (1+(1+(m+1))),
    Function.iterate_add_apply _ 1 (1+(m+1)), Function.iterate_add_apply _ 1 (m+1),
    Function.iterate_add_apply _ m 1]
  simp only [Function.iterate_one]
  rw [champion_A_zero _ _ ha, champion_sweep_right _ _ _ hr, champion_B_zero _ _ hb,
    champion_C_zero _ _ hc, champion_D_zero _ _ hd]
  change (some (0:Fin 5),p+1+m+1+1-1,writeOne t2 (p+1+m+1+1)) = _
  congr 2
  · omega
  · funext j
    dsimp [t2,t1,t0,tape,writeOne,runTape]
    split_ifs <;> try rfl
    all_goals first
    | apply (decide_eq_true (by omega)).symm
    | apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

private def processedTape (p : ℤ) (k r : ℕ) (j : ℤ) : Bool :=
  decide ((p ≤ j ∧ j < p+r) ∨
    (p+r-1 < j ∧ j ≤ p+3*(k:ℤ)+r+2 ∧ (j-(p+r-1))%3 = 0) ∨
    j = p+3*(k:ℤ)+r+3)

private theorem run_process (p : ℤ) (k r : ℕ) :
    (tmStep5 stepChampion)^[6*k+r+7] (runCfg p (3*k+r)) =
      (some 0,p+r-1,processedTape p k r) := by
  rw [show 6*k+r+7 = 3*(k+1)+(3*k+r+4) by omega,
    Function.iterate_add_apply, run_extend]
  have h (j : ℤ) (h1 : p+(3*k+r:ℕ)+2-3*((k+1:ℕ):ℤ) < j)
      (h2 : j ≤ p+(3*k+r:ℕ)+2) : runTape (p-1) (3*k+r+4) j = true :=
    decide_eq_true (by omega)
  rw [champion_sweep_triples _ _ _ h]
  congr 2
  · omega
  · funext j
    unfold markTriples processedTape runTape
    split_ifs
    all_goals apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega


private theorem phase_zero_tape (p : ℤ) (k : ℕ) :
    ((some 0,p+(0:ℕ)-1,processedTape p k 0) : MachineConfig) =
      blockCfg (p-1) 0 (k+1) := by
  unfold blockCfg
  congr 2
  · omega
  · funext j
    unfold processedTape blockTape
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

private theorem run_phase_zero (p : ℤ) (k : ℕ) :
    (tmStep5 stepChampion)^[5*k*k+19*k+15] (runCfg p (3*k)) =
      runCfg (p-1-2*((k+1:ℕ):ℤ)) (5*k+6) := by
  have steps : 5*k*k+19*k+15 = (k+1)*(2*0+3+5*(k+1))+(6*k+0+7) := by ring
  have start : runCfg p (3*k) = runCfg p (3*k+0) := rfl
  rw [steps, Function.iterate_add_apply, start, run_process p k 0, phase_zero_tape,
    block_finish, block_zero]
  congr 1
  omega

private theorem phase_one_enter (p : ℤ) (k : ℕ) :
    (tmStep5 stepChampion)^[5] (some 0,p,processedTape p k 1) = blockCfg (p-3) 3 (k+1) := by
  let tape := processedTape p k 1
  let extended := writeOne tape (p-1)
  have ha : tape p = true := decide_eq_true (by omega)
  have hc : tape (p-1) = false := decide_eq_false (by omega)
  have hl (j : ℤ) (h1 : p-1+1-(2:ℕ) < j) (h2 : j ≤ p-1+1) :
      extended j = true := by
    dsimp [extended, writeOne]
    split_ifs
    · rfl
    · exact decide_eq_true (by omega)
  have hd : extended (p-1+1-(2:ℕ)) = false := by
    dsimp [extended, writeOne]
    rw [ite_eq_right (by omega)]
    exact decide_eq_false (by omega)
  change (tmStep5 stepChampion)^[5] (some 0,p,tape) = _
  change (tmStep5 stepChampion)^[1+(2+(1+1))] (some 0,p,tape) = _
  rw [Function.iterate_add_apply _ 1 (2+(1+1)),
    Function.iterate_add_apply _ 2 (1+1)]
  have firstTwo : (tmStep5 stepChampion)^[1+1] (some 0,p,tape) =
      (some 3,p-1+1,extended) := by
    rw [Function.iterate_add_apply _ 1 1, Function.iterate_one,
      champion_A_one _ _ ha, champion_C_zero _ _ hc]
  rw [firstTwo, Function.iterate_one, champion_sweep_left _ _ _ hl, champion_D_zero _ _ hd]
  unfold blockCfg
  congr 2
  · omega
  · funext j
    dsimp [extended, tape, writeOne, processedTape, blockTape]
    split_ifs <;> try rfl
    all_goals first
      | apply (decide_eq_true (by omega)).symm
      | apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

private theorem run_phase_one (p : ℤ) (k : ℕ) :
    (tmStep5 stepChampion)^[5*k*k+25*k+27] (runCfg p (3*k+1)) =
      runCfg (p-3-2*((k+1:ℕ):ℤ)) (5*k+9) := by
  have steps : 5*k*k+25*k+27 = (k+1)*(2*3+3+5*(k+1))+(5+(6*k+1+7)) := by ring
  rw [steps, Function.iterate_add_apply, Function.iterate_add_apply _ 5 (6*k+1+7),
    run_process, show p+(1:ℕ)-1=p by omega, phase_one_enter, block_finish, block_zero]
  congr 1
  omega

private theorem run_phase_two_penultimate (p : ℤ) (k : ℕ) :
    (tmStep5 stepChampion)^[6*k+11] (runCfg p (3*k+2)) =
      (some 4,p-1,eraseCell (processedTape p k 2) p) := by
  have h1 : processedTape p k 2 (p+1) = true := decide_eq_true (by omega)
  have h0 : processedTape p k 2 p = true := decide_eq_true (by omega)
  rw [show 6*k+11 = 2+(6*k+2+7) by omega, Function.iterate_add_apply,
    run_process, show p+(2:ℕ)-1=p+1 by omega]
  rw [show (2:ℕ) = (1:ℕ).succ from rfl, Function.iterate_succ_apply, Function.iterate_one,
    champion_A_one _ _ h1, show p+1-1=p by omega, champion_C_one _ _ h0]

private theorem run_phase_two_halt (p : ℤ) (k : ℕ) :
    ((tmStep5 stepChampion)^[6*k+12] (runCfg p (3*k+2))).1 = none := by
  have hb : eraseCell (processedTape p k 2) p (p-1) = false := by
    unfold eraseCell
    rw [ite_eq_right (by omega)]
    exact decide_eq_false (by omega)
  rw [show 6*k+12 = (6*k+11).succ by omega, Function.iterate_succ_apply',
    run_phase_two_penultimate]
  simp only [tmStep5, hb, stepChampion]



private theorem start_blank : runCfg 0 0 = (some 0,0,fun _ => false) := by
  unfold runCfg
  congr 2
  funext j
  unfold runTape
  exact decide_eq_false (by omega)

private theorem champion_path_1 :
    (tmStep5 stepChampion)^[15] (runCfg 0 0) = runCfg (-3) 6 := by
  exact run_phase_zero (0) 0

private theorem champion_path_2 :
    (tmStep5 stepChampion)^[88] (runCfg 0 0) = runCfg (-10) 16 := by
  change (tmStep5 stepChampion)^[73+15] (runCfg 0 0) = _
  rw [Function.iterate_add_apply, champion_path_1]
  exact run_phase_zero (-3) 2

private theorem champion_path_3 :
    (tmStep5 stepChampion)^[365] (runCfg 0 0) = runCfg (-25) 34 := by
  change (tmStep5 stepChampion)^[277+88] (runCfg 0 0) = _
  rw [Function.iterate_add_apply, champion_path_2]
  exact run_phase_one (-10) 5

private theorem champion_path_4 :
    (tmStep5 stepChampion)^[1272] (runCfg 0 0) = runCfg (-52) 64 := by
  change (tmStep5 stepChampion)^[907+365] (runCfg 0 0) = _
  rw [Function.iterate_add_apply, champion_path_3]
  exact run_phase_one (-25) 11

private theorem champion_path_5 :
    (tmStep5 stepChampion)^[4029] (runCfg 0 0) = runCfg (-99) 114 := by
  change (tmStep5 stepChampion)^[2757+1272] (runCfg 0 0) = _
  rw [Function.iterate_add_apply, champion_path_4]
  exact run_phase_one (-52) 21

private theorem champion_path_6 :
    (tmStep5 stepChampion)^[11986] (runCfg 0 0) = runCfg (-178) 196 := by
  change (tmStep5 stepChampion)^[7957+4029] (runCfg 0 0) = _
  rw [Function.iterate_add_apply, champion_path_5]
  exact run_phase_zero (-99) 38

private theorem champion_path_7 :
    (tmStep5 stepChampion)^[34763] (runCfg 0 0) = runCfg (-313) 334 := by
  change (tmStep5 stepChampion)^[22777+11986] (runCfg 0 0) = _
  rw [Function.iterate_add_apply, champion_path_6]
  exact run_phase_one (-178) 65

private theorem champion_path_8 :
    (tmStep5 stepChampion)^[99170] (runCfg 0 0) = runCfg (-540) 564 := by
  change (tmStep5 stepChampion)^[64407+34763] (runCfg 0 0) = _
  rw [Function.iterate_add_apply, champion_path_7]
  exact run_phase_one (-313) 111

private theorem champion_path_9 :
    (tmStep5 stepChampion)^[279477] (runCfg 0 0) = runCfg (-919) 946 := by
  change (tmStep5 stepChampion)^[180307+99170] (runCfg 0 0) = _
  rw [Function.iterate_add_apply, champion_path_8]
  exact run_phase_zero (-540) 188

private theorem champion_path_10 :
    (tmStep5 stepChampion)^[783504] (runCfg 0 0) = runCfg (-1554) 1584 := by
  change (tmStep5 stepChampion)^[504027+279477] (runCfg 0 0) = _
  rw [Function.iterate_add_apply, champion_path_9]
  exact run_phase_one (-919) 315

private theorem champion_path_11 :
    (tmStep5 stepChampion)^[2187471] (runCfg 0 0) = runCfg (-2613) 2646 := by
  change (tmStep5 stepChampion)^[1403967+783504] (runCfg 0 0) = _
  rw [Function.iterate_add_apply, champion_path_10]
  exact run_phase_zero (-1554) 528

private theorem champion_path_12 :
    (tmStep5 stepChampion)^[6093864] (runCfg 0 0) = runCfg (-4380) 4416 := by
  change (tmStep5 stepChampion)^[3906393+2187471] (runCfg 0 0) = _
  rw [Function.iterate_add_apply, champion_path_11]
  exact run_phase_zero (-2613) 882

private theorem champion_path_13 :
    (tmStep5 stepChampion)^[16955767] (runCfg 0 0) = runCfg (-7327) 7366 := by
  change (tmStep5 stepChampion)^[10861903+6093864] (runCfg 0 0) = _
  rw [Function.iterate_add_apply, champion_path_12]
  exact run_phase_zero (-4380) 1472

private theorem champion_path_14 :
    (tmStep5 stepChampion)^[47152294] (runCfg 0 0) = runCfg (-12242) 12284 := by
  change (tmStep5 stepChampion)^[30196527+16955767] (runCfg 0 0) = _
  rw [Function.iterate_add_apply, champion_path_13]
  exact run_phase_one (-7327) 2455

private theorem champion_not_halted :
    ((tmStep5 stepChampion)^[47176869] (runCfg 0 0)).1 ≠ none := by
  change ((tmStep5 stepChampion)^[24575+47152294] (runCfg 0 0)).1 ≠ none
  rw [Function.iterate_add_apply, champion_path_14]
  have h := run_phase_two_penultimate (-12242) 4094
  change (tmStep5 stepChampion)^[24575] (runCfg (-12242) 12284) = _ at h
  rw [h]
  exact Option.some_ne_none _

private theorem champion_halted :
    ((tmStep5 stepChampion)^[47176870] (runCfg 0 0)).1 = none := by
  change ((tmStep5 stepChampion)^[24576+47152294] (runCfg 0 0)).1 = none
  rw [Function.iterate_add_apply, champion_path_14]
  exact run_phase_two_halt (-12242) 4094

theorem target_bound : target_pred (47176870) := by
  refine ⟨stepChampion, 47176870, by norm_num, by norm_num, ?_, ?_⟩
  · rw [← start_blank]
    exact champion_not_halted
  · rw [← start_blank]
    exact champion_halted

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
