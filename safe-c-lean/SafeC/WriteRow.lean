-- Writes in a row to one struct, checked against its `_Invariant` after the last (core-language.md). Between
-- the first and the last nothing is known from the `_Invariant` of any struct of that type, and nothing that
-- could rely on it runs: a call, a copy of a struct, a return, a signal handler that reads one.
namespace SafeC.WriteRow

/-- The structs of one type, by address; each is its fields, by number. -/
abbrev St := Nat → Nat → Int

def St.set (st : St) (o f : Nat) (z : Int) : St :=
  fun p g => if p = o ∧ g = f then z else st p g

inductive Stmt where
  /-- `o->f = e;` -/
  | write (o f : Nat) (e : St → Int)
  /-- An access that is in bounds where `c` holds. -/
  | access (c : St → Bool)
  /-- `*o = *p;` -/
  | copy (o p : Nat)

/-- A signal arrives before a statement where `sig` says so; its handler makes the access `hd`. -/
def run (hd : St → Bool) (sig : Nat → Bool) : Nat → St → List Stmt → Option St
  | n, st, [] => if sig n && !hd st then none else some st
  | n, st, s :: ss =>
    if sig n && !hd st then none else
    match s with
    | .write o f e => run hd sig (n + 1) (st.set o f (e st)) ss
    | .access c => if c st then run hd sig (n + 1) st ss else none
    | .copy o p => run hd sig (n + 1) (fun q => if q = o then st p else st q) ss

structure Rules where
  /-- Nothing is known from the `_Invariant` while a row is open. -/
  unknownInRow : Bool
  /-- A copy of a struct ends the row before it. -/
  copyEnds : Bool
  /-- The end of a row proves the `_Invariant`. -/
  endProved : Bool
  /-- A handler reads no struct with an `_Invariant`. -/
  handlerReadsNone : Bool

def Rules.full : Rules := ⟨true, true, true, true⟩

variable (I : (Nat → Int) → Prop)

/-- Every struct keeps its `_Invariant`. -/
def Kept (st : St) : Prop := ∀ o, I (st o)

/-- `Ok R I row P ss`: from a state with facts `P`, and with the row of writes to `row` open if there is one,
`ss` is accepted. -/
inductive Ok (R : Rules) : Option Nat → (St → Prop) → List Stmt → Prop
  | nil : Ok R none P []
  /-- A write opens a row, or is the next of the one that is open. -/
  | write {row P Q o f e ss} : (row = none ∨ row = some o) → (∀ st, P st → Q (st.set o f (e st))) → Ok R (some o) Q ss →
      Ok R row P (.write o f e :: ss)
  | close {P o ss} : (∀ st, P st → I (st o)) → Ok R none P ss → Ok R (some o) P ss
  | closeUnproved : R.endProved = false → Ok R none P ss → Ok R (some o) P ss
  | access : (∀ st, P st → Kept I st → c st = true) → Ok R none P ss → Ok R none P (.access c :: ss)
  | accessInRow : (∀ st, P st → c st = true) → Ok R (some o) P ss → Ok R (some o) P (.access c :: ss)
  | accessInRowKnown : R.unknownInRow = false → (∀ st, P st → Kept I st → c st = true) →
      Ok R (some o) P ss → Ok R (some o) P (.access c :: ss)
  | copy {P Q o p ss} : (∀ st, P st → Q (fun q => if q = o then st p else st q)) → Ok R none Q ss →
      Ok R none P (.copy o p :: ss)
  | copyInRow : R.copyEnds = false → (∀ st, P st → Q (fun q => if q = o then st p else st q)) →
      Ok R (some r) Q ss → Ok R (some r) P (.copy o p :: ss)

/-- The handler's access is in bounds whatever the structs hold; with the rule off, where each keeps its
`_Invariant`. -/
def HandlerOk (R : Rules) (hd : St → Bool) : Prop :=
  ∀ st, (R.handlerReadsNone = false → Kept I st) → hd st = true

/-- Every struct but the one of the open row keeps its `_Invariant`. -/
def KeptBut (row : Option Nat) (st : St) : Prop := ∀ o, row ≠ some o → I (st o)

/-- An accepted program makes no access out of bounds, whenever signals arrive, and ends with every
`_Invariant` kept. -/
theorem row_sound {hd : St → Bool} (hhd : HandlerOk I Rules.full hd) (sig : Nat → Bool) :
    ∀ {row P ss}, Ok I Rules.full row P ss → ∀ n st, P st → KeptBut I row st →
      ∃ st', run hd sig n st ss = some st' ∧ Kept I st' := by
  have hsig : ∀ n st, (sig n && !hd st) = false := fun n st => by
    simp [hhd st (fun h => by simp [Rules.full] at h)]
  intro row P ss h
  induction h with
  | nil => intro n st _ hk; exact ⟨st, by simp [run, hsig], fun o => hk o (by simp)⟩
  | @write row P Q o f e ss hrow hq _ ih =>
    intro n st hP hk
    simp only [run, hsig]
    refine ih (n + 1) _ (hq st hP) fun p hp => ?_
    have hne : p ≠ o := fun h => hp (by rw [h])
    have : st.set o f (e st) p = st p := by funext g; simp [St.set, hne]
    rw [this]
    exact hk p (by rcases hrow with h | h <;> rw [h] <;> simp <;> exact fun h => hne h.symm)
  | @close P o ss hi _ ih =>
    intro n st hP hk
    refine ih n st hP fun p _ => ?_
    by_cases h : p = o
    · rw [h]; exact hi st hP
    · exact hk p (by simp; exact fun h' => h h'.symm)
  | closeUnproved h => simp [Rules.full] at h
  | access hc _ ih =>
    intro n st hP hk
    simp only [run, hsig, hc st hP fun o => hk o (by simp)]
    exact ih (n + 1) st hP hk
  | accessInRow hc _ ih =>
    intro n st hP hk
    simp only [run, hsig, hc st hP]
    exact ih (n + 1) st hP hk
  | accessInRowKnown h => simp [Rules.full] at h
  | @copy P Q o p ss hq _ ih =>
    intro n st hP hk
    simp only [run, hsig]
    refine ih (n + 1) _ (hq st hP) fun q _ => ?_
    by_cases h : q = o
    · simp only [h, ↓reduceIte]; exact hk p (by simp)
    · simp only [h, ↓reduceIte]; exact hk q (by simp)
  | copyInRow h => simp [Rules.full] at h

/-! ## A row is accepted, and each rule is needed

`struct ring { int pos, len; char buf[64]; } _Invariant(0 <= pos && 0 <= len && pos + len <= 63);`, with `pos`
field 0 and `len` field 1. -/

def ring (s : Nat → Int) : Prop := 0 ≤ s 0 ∧ 0 ≤ s 1 ∧ s 0 + s 1 ≤ 63

/-- `o->buf[o->pos]` -/
def inBuf (o : Nat) (st : St) : Bool := decide (0 ≤ st o 0 ∧ st o 0 < 64)

def quiet : St → Bool := fun _ => true
def never : Nat → Bool := fun _ => false
def empty : St := fun _ _ => 0

theorem empty_kept : Kept ring empty := fun _ => by simp [ring, empty]

theorem quiet_ok (R : Rules) : HandlerOk ring R quiet := fun _ _ => rfl

/-- `r->pos = 60; r->len = 3; r->buf[r->pos];`: each write alone could break the `_Invariant`. -/
def move (len : Int) : List Stmt := [.write 0 0 fun _ => 60, .write 0 1 fun _ => len, .access (inBuf 0)]

theorem move_ok : Ok ring Rules.full none (fun _ => True) (move 3) :=
  .write (Q := fun st => st 0 0 = 60) (.inl rfl) (fun st _ => by simp [St.set])
    (.write (Q := fun st => st 0 0 = 60 ∧ st 0 1 = 3) (.inr rfl) (fun st h => by simp [St.set, h])
      (.close (fun st h => by simp [ring, h.1, h.2])
        (.access (fun st h _ => by simp [inBuf, h.1]) .nil)))

/-- What a program that goes wrong, or ends with a broken `_Invariant`, is not. -/
theorem rejected {hd ss} (hhd : HandlerOk ring Rules.full hd) {sig}
    (h : ∀ st', run hd sig 0 empty ss = some st' → ¬ Kept ring st') :
    ¬ Ok ring Rules.full none (fun _ => True) ss := fun hok =>
  have ⟨st', hr, hk⟩ := row_sound ring hhd sig hok 0 empty trivial fun o _ => empty_kept o
  h st' hr hk

/-- `r->pos = 100; q->buf[q->pos]; r->pos = 0;` with `q == r`, and the `_Invariant` of `*q` taken as known. -/
def reads : List Stmt := [.write 0 0 fun _ => 100, .access (inBuf 0), .write 0 0 fun _ => 0, .write 0 1 fun _ => 0]

theorem need_unknownInRow :
    Ok ring { Rules.full with unknownInRow := false } none (fun _ => True) reads ∧
    run quiet never 0 empty reads = none ∧ ¬ Ok ring Rules.full none (fun _ => True) reads := by
  have hr : run quiet never 0 empty reads = none := by simp [run, reads, never, inBuf, St.set]
  refine ⟨?_, hr, rejected (quiet_ok _) (sig := never) fun st' h => by rw [hr] at h; simp at h⟩
  refine .write (Q := fun _ => True) (.inl rfl) (fun _ _ => trivial) (.accessInRowKnown rfl (fun st _ hk => ?_)
    (.write (Q := fun st => st 0 0 = 0) (.inr rfl) (fun st _ => by simp [St.set])
      (.write (Q := fun st => st 0 0 = 0 ∧ st 0 1 = 0) (.inr rfl) (fun st h => by simp [St.set, h])
        (.close (fun st h => by simp [ring, h.1, h.2]) .nil))))
  have := hk 0; simp only [ring] at this; simp [inBuf]; omega

/-- `r->pos = 100; *q = *r; r->pos = 0; r->len = 0; q->buf[q->pos];` -/
def exports : List Stmt :=
  [.write 0 0 fun _ => 100, .copy 1 0, .write 0 0 fun _ => 0, .write 0 1 fun _ => 0, .access (inBuf 1)]

theorem need_copyEnds :
    Ok ring { Rules.full with copyEnds := false } none (fun _ => True) exports ∧
    run quiet never 0 empty exports = none ∧ ¬ Ok ring Rules.full none (fun _ => True) exports := by
  have hr : run quiet never 0 empty exports = none := by simp [run, exports, never, inBuf, St.set]
  refine ⟨?_, hr, rejected (quiet_ok _) (sig := never) fun st' h => by rw [hr] at h; simp at h⟩
  refine .write (Q := fun _ => True) (.inl rfl) (fun _ _ => trivial)
    (.copyInRow (Q := fun _ => True) rfl (fun _ _ => trivial)
    (.write (Q := fun st => st 0 0 = 0) (.inr rfl) (fun st _ => by simp [St.set])
      (.write (Q := fun st => st 0 0 = 0 ∧ st 0 1 = 0) (.inr rfl) (fun st h => by simp [St.set, h])
        (.close (fun st h => by simp [ring, h.1, h.2]) (.access (fun st _ hk => ?_) .nil)))))
  have := hk 1; simp only [ring] at this; simp [inBuf]; omega

/-- `r->pos = 60; r->len = 4;`: the row ends with `pos + len` at 64. -/
theorem need_endProved :
    Ok ring { Rules.full with endProved := false } none (fun _ => True) (move 4) ∧
    (∀ st', run quiet never 0 empty (move 4) = some st' → ¬ Kept ring st') ∧
    ¬ Ok ring Rules.full none (fun _ => True) (move 4) := by
  have hr : ∀ st', run quiet never 0 empty (move 4) = some st' → ¬ Kept ring st' := fun st' h hk => by
    simp [run, move, never, inBuf, St.set] at h
    have := hk 0; rw [← h] at this; simp [ring, St.set] at this
  exact ⟨.write (Q := fun st => st 0 0 = 60) (.inl rfl) (fun st _ => by simp [St.set])
    (.write (Q := fun st => st 0 0 = 60) (.inr rfl) (fun st h => by simp [St.set, h])
      (.closeUnproved rfl (.access (fun st h _ => by simp [inBuf, h]) .nil))), hr,
    rejected (quiet_ok _) (sig := never) hr⟩

/-- `r->pos = 100; r->pos = 0; r->len = 0;`, with a handler that reads `r->buf[r->pos]` and a signal between
the first two writes. The program is accepted either way: the rule is on the handler. -/
def reset : List Stmt := [.write 0 0 fun _ => 100, .write 0 0 fun _ => 0, .write 0 1 fun _ => 0]

theorem need_handlerReadsNone :
    Ok ring Rules.full none (fun _ => True) reset ∧
    HandlerOk ring { Rules.full with handlerReadsNone := false } (inBuf 0) ∧
    run (inBuf 0) (· == 1) 0 empty reset = none ∧ ¬ HandlerOk ring Rules.full (inBuf 0) := by
  refine ⟨?_, fun st h => ?_, by simp [run, reset, inBuf, St.set], fun h => ?_⟩
  · exact .write (Q := fun _ => True) (.inl rfl) (fun _ _ => trivial)
      (.write (Q := fun st => st 0 0 = 0) (.inr rfl) (fun st _ => by simp [St.set])
        (.write (Q := fun st => st 0 0 = 0 ∧ st 0 1 = 0) (.inr rfl) (fun st h => by simp [St.set, h])
          (.close (fun st h => by simp [ring, h.1, h.2]) .nil)))
  · have := h rfl 0; simp only [ring] at this; simp [inBuf]; omega
  · have := h (fun _ _ => 100) (fun h => by simp [Rules.full] at h); simp [inBuf] at this

end SafeC.WriteRow
