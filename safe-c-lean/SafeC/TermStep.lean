-- Static bounds: a step of a terminated pointer field read through a local pointer (`r->p++`, static-bounds.md,
-- Terminated strings). A test that `*r->p` is not the terminator lets `r->p` step once. Any store or call ends
-- the fact, as does a write of `r` or a step. Stores and calls are the type system's: each keeps every field's
-- terminator at or after its position (`Typed`), which this model assumes and does not prove. Assumed too, and
-- not checked here: a string is never a cursor object; a store to, or a declaration of, a local no pointer can
-- reach (its address never taken, and no array of it ever decayed to a pointer except to be subscripted) changes no
-- cursor object, so the code keeps the facts across it; and the prover counts every other store, call, declaration
-- and compound literal, and every element of a class not reviewed as writing nothing, as a `havoc`, by its
-- classification of CFG elements, which this file cannot check.
namespace SafeC.TermStep

def upd {α : Type} (f : Nat → α) (x : Nat) (v : α) : Nat → α := fun y => if y = x then v else f y

/-- Locals `r` holding a cursor object `ptr r`; field `f` of a cursor object `o` holds the position `cur o f` in
the string `str o f`; a string `s` has `len s` bytes `mem s i`. Cursor objects and strings are separate memory. -/
structure St where
  ptr : Nat → Nat
  cur : Nat → Nat → Int
  str : Nat → Nat → Nat
  len : Nat → Nat
  mem : Nat → Nat → Int

/-- A fact's key: a local `r` and a field `f` of the object it points to (`r->f`, `r->a.f`). -/
abbrev Key := Nat × Nat

/-- The byte `*r->f`. -/
def St.elem (st : St) (k : Key) : Int := st.mem (st.str (st.ptr k.1) k.2) (st.cur (st.ptr k.1) k.2).toNat

/-- Every field is terminated: a 0 lies at or after its position, within its string. -/
def WF (st : St) : Prop :=
  ∀ o f, 0 ≤ st.cur o f ∧ ∃ t : Nat, (st.cur o f).toNat ≤ t ∧ t < st.len (st.str o f) ∧ st.mem (st.str o f) t = 0

inductive Stmt where
  | skip
  | seq (s t : Stmt)
  /-- `r = r'`. -/
  | setPtr (r r' : Nat)
  /-- Any store or call, and a declaration or compound literal evaluated again. -/
  | havoc (f : St → St)
  /-- `if (*r->f != 0) s else t`. -/
  | ifNZ (k : Key) (s t : Stmt)
  /-- `while (*r->f != 0) s`. -/
  | whileNZ (k : Key) (s : Stmt)
  /-- `r->f++`: UB from the terminator. -/
  | step (k : Key)

inductive Out where
  | ok (st : St)
  | ub
  | outOfFuel

def Out.then (o : Out) (f : St → Out) : Out :=
  match o with
  | .ok st => f st
  | .ub => .ub
  | .outOfFuel => .outOfFuel

def Out.isUB : Out → Bool
  | .ub => true
  | _ => false

def St.stepped (st : St) (k : Key) : St :=
  { st with cur := upd st.cur (st.ptr k.1) (upd (st.cur (st.ptr k.1)) k.2 (st.cur (st.ptr k.1) k.2 + 1)) }

def exec : Nat → St → Stmt → Out
  | 0, _, _ => .outOfFuel
  | n + 1, st, s =>
    match s with
    | .skip => .ok st
    | .seq s t => (exec n st s).then fun st' => exec n st' t
    | .setPtr r r' => .ok { st with ptr := upd st.ptr r (st.ptr r') }
    | .havoc f => .ok (f st)
    | .ifNZ k s t => if st.elem k ≠ 0 then exec n st s else exec n st t
    | .whileNZ k s => if st.elem k ≠ 0 then (exec n st s).then fun st' => exec n st' (.whileNZ k s) else .ok st
    | .step k => if st.elem k = 0 then .ub else .ok (st.stepped k)

/-- Each store and call the program makes keeps every field terminated. -/
def Typed : Stmt → Prop
  | .skip => True
  | .seq s t => Typed s ∧ Typed t
  | .setPtr _ _ => True
  | .havoc f => ∀ st, WF st → WF (f st)
  | .ifNZ _ s t => Typed s ∧ Typed t
  | .whileNZ _ s => Typed s
  | .step _ => True

/-- The facts: the keys whose `*r->f` is known not to be the terminator. -/
def Holds (F : List Key) (st : St) : Prop := ∀ k ∈ F, st.elem k ≠ 0

/-- The checker. A write of `r` drops the keys on `r`; a store, a call or a step drops every fact. -/
inductive Ok : List Key → Stmt → List Key → Prop
  | skip : Ok F .skip F
  | seq : Ok F s G → Ok G t H → Ok F (.seq s t) H
  | setPtr : Ok F (.setPtr r r') (F.filter (·.1 ≠ r))
  | havoc : Ok F (.havoc f) []
  | ifNZ : Ok (k :: F) s G → Ok F t G → Ok F (.ifNZ k s t) G
  | whileNZ : Ok (k :: J) s J → Ok J (.whileNZ k s) J
  | step : k ∈ F → Ok F (.step k) []
  | weaken : (∀ x ∈ F₁, x ∈ F) → Ok F₁ s G₁ → (∀ x ∈ G, x ∈ G₁) → Ok F s G

def Safe (Q : St → Prop) : Out → Prop
  | .ok st => Q st
  | .ub => False
  | .outOfFuel => True

theorem Safe.mono {Q Q' : St → Prop} (h : ∀ st, Q st → Q' st) : ∀ {o : Out}, Safe Q o → Safe Q' o
  | .ok st, s => h st s
  | .ub, s => s
  | .outOfFuel, _ => trivial

theorem Safe.then {Q S : St → Prop} {o : Out} {f : St → Out} (ho : Safe Q o)
    (hf : ∀ st, Q st → Safe S (f st)) : Safe S (o.then f) := by
  cases o with
  | ok st => exact hf st ho
  | ub => exact ho.elim
  | outOfFuel => trivial

/-- A step from a byte that is not the terminator keeps every field terminated. -/
theorem St.stepped_cur (st : St) (k : Key) (o f : Nat) :
    (st.stepped k).cur o f = if o = st.ptr k.1 ∧ f = k.2 then st.cur o f + 1 else st.cur o f := by
  unfold St.stepped upd
  by_cases ho : o = st.ptr k.1 <;> by_cases hf : f = k.2 <;> simp [ho, hf]

theorem WF.stepped {st : St} {k : Key} (hW : WF st) (hz : st.elem k ≠ 0) : WF (st.stepped k) := by
  intro o f
  obtain ⟨h0, t, ht, hl, hm⟩ := hW o f
  have hs : (st.stepped k).str = st.str ∧ (st.stepped k).len = st.len ∧ (st.stepped k).mem = st.mem :=
    ⟨rfl, rfl, rfl⟩
  rw [hs.1, hs.2.1, hs.2.2, St.stepped_cur]
  by_cases hk : o = st.ptr k.1 ∧ f = k.2
  · obtain ⟨rfl, rfl⟩ := hk
    have hne : (st.cur (st.ptr k.1) k.2).toNat ≠ t := fun h => hz (by unfold St.elem; rw [h]; exact hm)
    simp only [and_self, ↓reduceIte]
    exact ⟨by omega, t, by omega, hl, hm⟩
  · simp only [hk, ↓reduceIte]
    exact ⟨h0, t, ht, hl, hm⟩

theorem WF.setPtr {st : St} {r r' : Nat} (hW : WF st) : WF { st with ptr := upd st.ptr r (st.ptr r') } := hW

theorem sound : ∀ (fuel : Nat) {F G : List Key} {s : Stmt}, Ok F s G → Typed s →
    ∀ (st : St), WF st → Holds F st → Safe (fun st' => WF st' ∧ Holds G st') (exec fuel st s) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _; trivial
  | succ n ihn =>
    intro F G s h
    induction h with
    | skip => intro _ st hW hF; exact ⟨hW, hF⟩
    | seq _ _ ih1 ih2 =>
      intro hT st hW hF
      exact Safe.then (ihn ‹_› hT.1 st hW hF) fun st' h' => ihn ‹_› hT.2 st' h'.1 h'.2
    | @setPtr F r r' =>
      intro _ st hW hF
      refine ⟨hW.setPtr, fun x hx => ?_⟩
      have hx' := List.mem_filter.mp hx
      have hxr : x.1 ≠ r := by simpa using hx'.2
      have := hF x hx'.1
      simpa [St.elem, upd, hxr] using this
    | havoc => intro hT st hW _; exact ⟨hT st hW, fun _ h => nomatch h⟩
    | ifNZ h1 h2 _ _ =>
      intro hT st hW hF
      simp only [exec]
      split
      · rename_i hz
        exact ihn h1 hT.1 st hW fun x hx => by
          cases List.mem_cons.mp hx with
          | inl h => subst h; exact hz
          | inr h => exact hF x h
      · exact ihn h2 hT.2 st hW hF
    | whileNZ hb _ =>
      intro hT st hW hF
      simp only [exec]
      split
      · rename_i hz
        exact Safe.then (ihn hb hT st hW fun x hx => by
          cases List.mem_cons.mp hx with
          | inl h => subst h; exact hz
          | inr h => exact hF x h) fun st' h' => ihn (.whileNZ hb) hT st' h'.1 h'.2
      · exact ⟨hW, hF⟩
    | step hr =>
      intro _ st hW hF
      have hz := hF _ hr
      simp only [exec, hz, ↓reduceIte]
      exact ⟨hW.stepped hz, fun _ h => nomatch h⟩
    | weaken hF hs hG ih =>
      intro hT st hW hH
      exact Safe.mono (fun _ h' => ⟨h'.1, fun x hx => h'.2 x (hG x hx)⟩)
        (ih hT st hW fun x hx => hH x (hF x hx))

/-- An accepted, typed program, started where every field is terminated and its facts hold, never steps past a
terminator. -/
theorem steps_sound {F G : List Key} {s : Stmt} (h : Ok F s G) (hT : Typed s) (fuel : Nat) (st : St)
    (hW : WF st) (hF : Holds F st) : (exec fuel st s).isUB = false := by
  have := sound fuel h hT st hW hF
  revert this; cases exec fuel st s <;> simp [Safe, Out.isUB]

theorem rejected {F G : List Key} {s : Stmt} (hT : Typed s) {fuel : Nat} {st : St} (hW : WF st)
    (hF : Holds F st) (hub : (exec fuel st s).isUB = true) : ¬ Ok F s G :=
  fun h => by rw [steps_sound h hT fuel st hW hF] at hub; exact absurd hub (by decide)

/-! ## Coherence: the rules accept parson's shapes -/

/-- `if (*r->p != '{') return; r->p++;` -/
example : Ok [] (.ifNZ (0, 0) (.step (0, 0)) .skip) [] :=
  .ifNZ (.step (List.mem_cons_self ..)) (.weaken (fun _ h => h) .skip (fun _ h => nomatch h))

/-- `while (*r->p == ' ') r->p++;` -/
example : Ok [] (.whileNZ (0, 0) (.step (0, 0))) [] := .whileNZ (.step (List.mem_cons_self ..))

/-- A test, a step, a test, a step. -/
example : Ok [] (.seq (.ifNZ (0, 0) (.step (0, 0)) .skip) (.ifNZ (0, 0) (.step (0, 0)) .skip)) [] :=
  .seq (.ifNZ (.step (List.mem_cons_self ..)) (.weaken (fun _ h => h) .skip (fun _ h => nomatch h)))
    (.ifNZ (.step (List.mem_cons_self ..)) (.weaken (fun _ h => h) .skip (fun _ h => nomatch h)))

/-! ## Each kill is needed: without it the rules would accept a step from the terminator -/

/-- Local 0 points to cursor object 0, whose field 0 is at 0 in "a\0" (string 0) and whose field 1 is at 0 in
"\0" (string 1); local 1 points to cursor object 1, whose fields are at 0 in "\0". -/
def ab : St := ⟨fun r => if r = 0 then 0 else 1, fun _ _ => 0, fun o f => if o = 0 ∧ f = 0 then 0 else 1,
  fun s => if s = 0 then 2 else 1, fun s i => if s = 0 ∧ i = 0 then 97 else 0⟩

theorem ab_wf : WF ab := by
  intro o f
  refine ⟨by simp [ab], if o = 0 ∧ f = 0 then 1 else 0, ?_, ?_, ?_⟩ <;>
    by_cases h : o = 0 ∧ f = 0 <;> simp_all [ab] <;> omega

theorem ab_holds : Holds [(0, 0)] ab := by
  intro k hk; simp at hk; subst hk; simp [St.elem, ab]

/-- A step keeps no fact: a second step lands past the terminator. -/
theorem need_step_kill : ¬ Ok [(0, 0)] (.seq (.step (0, 0)) (.step (0, 0))) G :=
  rejected (s := .seq (.step (0, 0)) (.step (0, 0))) (fuel := 3) ⟨trivial, trivial⟩ ab_wf ab_holds (by decide)

/-- The string's last byte, set to the terminator: a store kept typed. -/
def cut (st : St) : St := { st with mem := fun s i => if s = 0 then 0 else st.mem s i }

theorem cut_typed : ∀ st, WF st → WF (cut st) := by
  intro st hW o f
  obtain ⟨h0, t, ht, hl, hm⟩ := hW o f
  refine ⟨h0, t, ht, hl, ?_⟩
  simp only [cut]; split <;> simp_all

/-- A store keeps no fact. -/
theorem need_havoc_kill : ¬ Ok [(0, 0)] (.seq (.havoc cut) (.step (0, 0))) G :=
  rejected (s := .seq (.havoc cut) (.step (0, 0))) (fuel := 3) ⟨cut_typed, trivial⟩ ab_wf ab_holds (by decide)

/-- A write of `r` drops its facts: `r` now names the cursor at "\0". -/
theorem need_setPtr_kill : ¬ Ok [(0, 0)] (.seq (.setPtr 0 1) (.step (0, 0))) G :=
  rejected (s := .seq (.setPtr 0 1) (.step (0, 0))) (fuel := 3) ⟨trivial, trivial⟩ ab_wf ab_holds (by decide)

/-- A key names the field as well as the local: the fact on `r->p` says nothing of `r->q`, at "\0". -/
theorem need_field_key : ¬ Ok [(0, 0)] (.step (0, 1)) G :=
  rejected (s := .step (0, 1)) (fuel := 1) trivial ab_wf ab_holds (by decide)

end SafeC.TermStep
