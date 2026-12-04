import Pass46RowChecker

namespace TwinBrunSieve.Certificate46
open Certificate43 Certificate44 Certificate45

/-- Integer checkpoints prevent repeated expansion of nested interval powers. -/
structure TrigState where
  sp : Box
  cp : Box
  sa : Box
  ca : Box
  deriving DecidableEq, Repr

def initialState (S : ℤ) (X : Box) : TrigState :=
  ⟨X,mul S X X,point S 0,point S 1⟩

def stepState (S : ℤ) (X : Box) (n : ℕ) (s : TrigState) : TrigState :=
  ⟨mul S s.sp (mul S X X),mul S s.cp (mul S X X),
    altAdd n s.sa (divide S s.sp (point S ((2*n+1).factorial : ℤ))),
    altAdd (n+1) s.ca (divide S s.cp (point S ((2*n+2).factorial : ℤ)))⟩

def terminalState (s : TrigState) : List TrigState → TrigState
  | [] => s
  | t::ts => terminalState t ts

def checkTraceFrom (S : ℤ) (X : Box) (n : ℕ) (s : TrigState) : List TrigState → Bool
  | [] => decide (n=15)
  | t::ts => decide (t=stepState S X n s) && checkTraceFrom S X (n+1) t ts

def Matches (S : ℤ) (X : Box) (n : ℕ) (s : TrigState) : Prop :=
  s.sp=oddPower S X n ∧ s.cp=evenPower S X n ∧
    s.sa=sinPartial S X n ∧ s.ca=cosPartial S X n

theorem initialState_matches (S : ℤ) (X : Box) : Matches S X 0 (initialState S X) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem stepState_matches {S : ℤ} {X : Box} {n : ℕ} {s : TrigState}
    (h : Matches S X n s) : Matches S X (n+1) (stepState S X n s) := by
  obtain ⟨hsp,hcp,hsa,hca⟩ := h
  simp only [Matches,stepState,hsp,hcp,hsa,hca,oddPower,evenPower,sinPartial,cosPartial,
    and_self]

/-- All checkpoint equations are checked; the final state equals the original evaluator. -/
theorem checkTraceFrom_sound {S : ℤ} {X : Box} {n : ℕ} {s : TrigState} {ts : List TrigState}
    (hm : Matches S X n s) (h : checkTraceFrom S X n s ts = true) :
    Matches S X 15 (terminalState s ts) := by
  induction ts generalizing n s with
  | nil =>
    have hn : n=15 := of_decide_eq_true h
    simpa only [terminalState,hn] using hm
  | cons t ts ih =>
    simp only [checkTraceFrom,Bool.and_eq_true] at h
    have hh := h
    have he : t=stepState S X n s := of_decide_eq_true hh.1
    apply ih (s := t) (n := n+1) _ hh.2
    rw [he]
    exact stepState_matches hm

def finishSin (S : ℤ) (s : TrigState) : Box :=
  inflateClip S s.sa (ceilDiv (radius s.sp) ((31 : ℕ).factorial : ℤ))

def finishCos (S : ℤ) (s : TrigState) : Box :=
  inflateClip S s.ca (ceilDiv (radius s.cp) ((32 : ℕ).factorial : ℤ))

theorem trace_sin_eq {S : ℤ} {X : Box} {s : TrigState} {ts : List TrigState}
    (hi : s=initialState S X) (h : checkTraceFrom S X 0 s ts = true) :
    finishSin S (terminalState s ts) = sinEval15 S X := by
  have hm := checkTraceFrom_sound (hi.symm ▸ initialState_matches S X) h
  simp only [finishSin,sinEval15,hm.1,hm.2.2.1]

theorem trace_cos_eq {S : ℤ} {X : Box} {s : TrigState} {ts : List TrigState}
    (hi : s=initialState S X) (h : checkTraceFrom S X 0 s ts = true) :
    finishCos S (terminalState s ts) = cosEval15 S X := by
  have hm := checkTraceFrom_sound (hi.symm ▸ initialState_matches S X) h
  simp only [finishCos,cosEval15,hm.2.1,hm.2.2.2]

structure Endpoint where
  k : ℤ
  angle : Box
  initial : TrigState
  steps : List TrigState
  sinBox : Box
  cosBox : Box
  deriving DecidableEq, Repr

def checkEndpoint (e : Endpoint) : Bool :=
  decide (e.angle=meshAngle e.k) && decide (e.initial=initialState candidateScale e.angle) &&
  checkTraceFrom candidateScale e.angle 0 e.initial e.steps &&
  decide (e.sinBox=finishSin candidateScale (terminalState e.initial e.steps)) &&
  decide (e.cosBox=finishCos candidateScale (terminalState e.initial e.steps))

theorem checkEndpoint_sound {e : Endpoint} (h : checkEndpoint e = true) :
    e.sinBox=meshSin e.k ∧ e.cosBox=meshCos e.k := by
  simp only [checkEndpoint,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha,hi⟩,ht⟩,hs⟩,hc⟩ := h
  constructor
  · rw [hs,trace_sin_eq hi ht,ha]
    rfl
  · rw [hc,trace_cos_eq hi ht,ha]
    rfl

end TwinBrunSieve.Certificate46
