-- Effect rows over the core (core-language.md): what a store or a call may change in memory, the frame rule that
-- keeps a fact no effect of the row reaches, and the triple `{A} code {B} ! row` of an instruction and of a list of
-- them. `H T y` says that an object of type `T` may hold cell `y`: the model has no types on memory, so the typed
-- write premise (a write of a `T` changes only what a `T` may hold) is what `H` stands for. `V y` says that cell `y` is
-- a
-- `_Thread_variable`'s: no pointer reaches it, and any code may change it with no effect in its row.
import SafeC.BoundsCoreCells

namespace SafeC.BoundsCore

/-- `bytes v k T`: `k` cells from the address in `v`, written as a `T`. `target v T zeros`: what the pointer `v`
reaches, written as a `T`, and with nothing but zeros where `zeros` says so. -/
inductive Eff where
  | bytes (v : Val) (k : Int) (T : Nat)
  | target (v : Val) (T : Nat) (zeros : Bool)

/-- A list of effects; or any memory a function may reach from the arguments `args` it does not promise to leave. -/
inductive Row where
  | only (es : List Eff)
  | any (args : List Val)

def Eff.May (H : Nat → Int → Prop) : Eff → Int → Prop
  | .bytes v k T, y => ∃ x lo hi, v = .ptr x lo hi ∧ x ≤ y ∧ y < x + k ∧ H T y
  | .target v T _, y => v.Meets y ∧ H T y

def Eff.zeros : Eff → Bool
  | .bytes .. => false
  | .target _ _ z => z

/-- The row may change cell `y`; with `nz`, to a value other than 0. -/
def Row.May (P : Prog) (H : Nat → Int → Prop) (m : Int → Val) (nz : Bool) : Row → Int → Prop
  | .only es, y => ∃ e ∈ es, (nz = true → e.zeros = false) ∧ e.May H y
  | .any args, y => Reach P args m y

/-- Memory `m'` is `m` after code with this row, which says nothing of a `_Thread_variable`. -/
def Row.Allows (P : Prog) (H : Nat → Int → Prop) (V : Int → Prop) (r : Row) (m m' : Int → Val) : Prop :=
  (∀ y, ¬ V y → ¬ r.May P H m false y → m' y = m y) ∧
    ∀ y, ¬ V y → ¬ r.May P H m true y → m' y = m y ∨ m' y = .int 0

/-- The row of code that writes nothing. -/
theorem Row.allows_refl {P : Prog} {H : Nat → Int → Prop} {V : Int → Prop} {r : Row}
    {m : Int → Val} : r.Allows P H V m m :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => .inl rfl⟩

/-- Subsumption: code whose effects are all in a declared row has the declared row. -/
theorem Row.allows_mono {P : Prog} {H : Nat → Int → Prop} {V : Int → Prop} {es fs : List Eff} {m m' : Int → Val}
    (hs : ∀ e ∈ es, e ∈ fs) (h : (Row.only es).Allows P H V m m') : (Row.only fs).Allows P H V m m' :=
  ⟨fun y hv hy => h.1 y hv fun ⟨e, he, hm⟩ => hy ⟨e, hs e he, hm⟩,
   fun y hv hy => h.2 y hv fun ⟨e, he, hm⟩ => hy ⟨e, hs e he, hm⟩⟩

/-- Sequence: the row of two pieces of code is the union of their rows. As a union it does not depend on order or
repetition (`Row.allows_mono`), and its unit is the empty row. -/
theorem Row.allows_append {P : Prog} {H : Nat → Int → Prop} {V : Int → Prop} {es fs : List Eff} {m m' m'' : Int → Val}
    (h : (Row.only es).Allows P H V m m') (h' : (Row.only fs).Allows P H V m' m'') :
    (Row.only (es ++ fs)).Allows P H V m m'' := by
  have hl : ∀ {nz y}, ¬ (Row.only (es ++ fs)).May P H m nz y → ¬ (Row.only es).May P H m nz y :=
    fun hy ⟨e, he, hm⟩ => hy ⟨e, List.mem_append_left _ he, hm⟩
  have hr : ∀ {nz y}, ¬ (Row.only (es ++ fs)).May P H m nz y → ¬ (Row.only fs).May P H m' nz y :=
    fun hy ⟨e, he, hm⟩ => hy ⟨e, List.mem_append_right _ he, hm⟩
  refine ⟨fun y hv hy => (h'.1 y hv (hr hy)).trans (h.1 y hv (hl hy)), fun y hv hy => ?_⟩
  rcases h'.2 y hv (hr hy) with h2 | h2
  · rw [h2]; exact h.2 y hv (hl hy)
  · exact .inr h2

/-- The frame rule for a kept cell or field place. -/
theorem Row.keeps_cell {P : Prog} {H : Nat → Int → Prop} {V : Int → Prop} {r : Row} {st st' : St} {y : Int}
    {q : Val → Prop}
    (h : r.Allows P H V st.mem st'.mem) (hv : ¬ V y) (hy : ¬ r.May P H st.mem false y)
    (hq : CellHolds y q st) :
    CellHolds y q st' := by
  simp only [CellHolds] at hq ⊢; rw [h.1 y hv hy]; exact hq

/-- A write inside the window of one object does not reach a cell outside the window. A slot of a call is made after
the call's parameters got their values, so what a parameter leads to is outside each slot's window. -/
theorem Row.bytes_apart {P : Prog} {H : Nat → Int → Prop} {m : Int → Val} {nz : Bool} {x lo hi k y : Int} {T : Nat}
    (hlo : lo ≤ x) (hhi : x + k ≤ hi) (hy : y < lo ∨ hi ≤ y) :
    ¬ (Row.only [.bytes (.ptr x lo hi) k T]).May P H m nz y := by
  rintro ⟨e, he, -, hm⟩
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨x', lo', hi', hv, h1, h2, -⟩ := hm
  simp only [Val.ptr.injEq] at hv
  omega

/-- The frame rule for a length: no effect reaches a cell of the string's window. -/
theorem Row.keeps_length {P : Prog} {H : Nat → Int → Prop} {V : Int → Prop} {r : Row} {st st' : St} {b n : Nat}
    {x lo hi : Int}
    (h : r.Allows P H V st.mem st'.mem) (hb : st.reg b = .ptr x lo hi) (hb' : st'.reg b = st.reg b)
    (hn : st'.reg n = st.reg n) (hv : ∀ y, lo ≤ y → y < hi → ¬ V y)
    (hy : ∀ y, lo ≤ y → y < hi → ¬ r.May P H st.mem false y)
    (hl : LengthHolds b n st) : LengthHolds b n st' := by
  obtain ⟨x', lo', hi', hp, hr⟩ := hl
  obtain ⟨rfl, rfl, rfl⟩ : x = x' ∧ lo = lo' ∧ hi = hi' := by simpa using hb.symm.trans hp
  exact ⟨x, lo, hi, hb'.trans hb, by rw [hn, hr, strLen_frame fun z h1 h2 => h.1 z (hv z h1 h2) (hy z h1 h2)]⟩

/-- The frame rule for a terminated string: every effect that reaches its window writes nothing but zeros, so the 0
stays, though its length may not. -/
theorem Row.keeps_terminated {P : Prog} {H : Nat → Int → Prop} {V : Int → Prop} {r : Row} {st st' : St} {p : Opd}
    {x lo hi : Int}
    (h : r.Allows P H V st.mem st'.mem) (hp : p.eval st = .ptr x lo hi) (hp' : p.eval st' = p.eval st)
    (hv : ∀ y, x ≤ y → y < hi → ¬ V y) (hy : ∀ y, x ≤ y → y < hi → ¬ r.May P H st.mem true y) (ht : (Cond.terminated
        p).eval st = true) :
    (Cond.terminated p).eval st' = true := by
  simp only [Cond.eval, hp', hp, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at ht ⊢
  obtain ⟨hlo, i, hi_lt, h0⟩ := ht
  refine ⟨hlo, i, hi_lt, ?_⟩
  rcases h.2 (x + i) (hv _ (by omega) (by omega)) (hy _ (by omega) (by omega)) with h1 | h1
  · exact h1.trans h0
  · exact h1

/-- What an instruction of `fn` that ends well guarantees: `B`, and memory as its row allows. The row is read in the
state before it. -/
def Triple (P : Prog) (H : Nat → Int → Prop) (V : Int → Prop) (ω : Nat → Int) (fn : Fn) (run : Fn → St → Out) (A : Assn)
    (is : List Inst) (B : Assn) (r : St → Row) : Prop :=
  ∀ st st', A st → steps P ω fn run is st = .ok st' → B st' ∧ (r st).Allows P H V st.mem st'.mem

/-- The row of `store a v` is the cell `a` points to, written as a `T`. -/
theorem Triple.store {P : Prog} {H : Nat → Int → Prop} {V : Int → Prop} {ω : Nat → Int} {fn : Fn} {run : Fn → St → Out}
    {A : Assn}
    {a T : Nat} {v : Opd} (hT : ∀ st x, A st → st.access a = some x → H T x) :
    Triple P H V ω fn run A [.store a v] (fun st' => ∃ st x, A st ∧ st.access a = some x ∧ st' = st.store x (v.eval st))
      fun st => .only [.bytes (st.reg a) 1 T] := by
  intro st st' hA h
  cases hx : st.access a with
  | none => simp [steps, step, hx, Out.then] at h
  | some x =>
    simp [steps, step, hx, Out.then] at h
    subst h
    have hr : ∃ lo hi, st.reg a = .ptr x lo hi := by
      simp only [St.access] at hx
      split at hx
      · split at hx <;> simp at hx; subst hx; exact ⟨_, _, ‹_›⟩
      · simp at hx
    obtain ⟨lo, hi, hr⟩ := hr
    have hne : ∀ nz y, ¬ (Row.only [.bytes (st.reg a) 1 T]).May P H st.mem nz y →
        (st.store x (v.eval st)).mem y = st.mem y := by
      intro nz y hy
      have : y ≠ x := fun hyx => hy ⟨_, List.mem_singleton.mpr rfl, fun _ => rfl, x, lo, hi, hr, by omega, by omega,
        hyx ▸ hT st x hA hx⟩
      simp [St.store, updI, this]
    exact ⟨⟨st, x, hA, hx, rfl⟩, fun y _ => hne false y, fun y _ hy => .inl (hne true y hy)⟩

/-- A store into a `_Thread_variable` has the empty row: every fact about other memory goes past it. -/
theorem Triple.store_thread {P : Prog} {H : Nat → Int → Prop} {V : Int → Prop} {ω : Nat → Int} {fn : Fn}
    {run : Fn → St → Out} {A : Assn} {a : Nat} {v : Opd} (hV : ∀ st x, A st → st.access a = some x → V x) :
    Triple P H V ω fn run A [.store a v] (fun _ => True) fun _ => .only [] := by
  intro st st' hA h
  cases hx : st.access a with
  | none => simp [steps, step, hx, Out.then] at h
  | some x =>
    simp [steps, step, hx, Out.then] at h
    subst h
    have hne : ∀ y, ¬ V y → (st.store x (v.eval st)).mem y = st.mem y := by
      intro y hy
      have : y ≠ x := fun hyx => hy (hyx ▸ hV st x hA hx)
      simp [St.store, updI, this]
    exact ⟨trivial, fun y hv _ => hne y hv, fun y hv _ => .inl (hne y hv)⟩

/-- The row of a call of a function with no body is the row its declaration gives, read of its arguments. -/
theorem Triple.call {P : Prog} {H : Nat → Int → Prop} {V : Int → Prop} {ω : Nat → Int} {fn : Fn} {run : Fn → St → Out}
    {A : Assn}
    {r f : Nat} {args : List Opd} {impl pre post} {row : List Val → Row} (hf : P.fns f = .ext impl pre post)
    (hw : ∀ vs m v m', impl vs m = some (v, m') → (row vs).Allows P H V m m') :
    Triple P H V ω fn run A [.call r f args] (fun st' => ∃ st, A st ∧ ∀ q, q ≠ r → st'.reg q = st.reg q)
      fun st => row (args.map (·.eval st)) := by
  intro st st' hA h
  simp only [steps, step, hf] at h
  cases hi : impl (args.map (·.eval st)) st.mem with
  | none => simp [hi, Out.then] at h
  | some vm =>
    simp only [hi, Out.then, Out.ok.injEq] at h
    subst h
    exact ⟨⟨st, hA, fun q hq => by simp [St.set, upd, hq]⟩, by simpa [St.set] using hw _ _ _ _ hi⟩

/-- Two pieces of code run in order. The second's row must not read what the first changes: it is the same list of
effects in every state after the first. -/
theorem Triple.append {P : Prog} {H : Nat → Int → Prop} {V : Int → Prop} {ω : Nat → Int} {fn : Fn} {run : Fn → St → Out}
    {A B C : Assn} {is js : List Inst} {es fs : St → List Eff} {gs : St → List Eff}
    (hi : Triple P H V ω fn run A is B fun st => .only (es st)) (hj : Triple P H V ω fn run B js C fun st => .only (fs
        st))
    (hg : ∀ st st', A st → steps P ω fn run is st = .ok st' → fs st' = gs st) :
    Triple P H V ω fn run A (is ++ js) C fun st => .only (es st ++ gs st) := by
  intro st st'' hA h
  have split_steps : ∀ (is : List Inst) (st : St), steps P ω fn run (is ++ js) st = .ok st'' →
      ∃ st', steps P ω fn run is st = .ok st' ∧ steps P ω fn run js st' = .ok st'' := by
    intro is
    induction is with
    | nil => intro st h; exact ⟨st, rfl, h⟩
    | cons i is ih =>
      intro st h
      simp only [List.cons_append, steps] at h ⊢
      cases hs : step P ω fn run st i with
      | ok s => rw [hs] at h; exact ih s h
      | _ => rw [hs] at h; simp [Out.then] at h
  obtain ⟨st', h1, h2⟩ := split_steps is st h
  obtain ⟨hB, hr⟩ := hi st st' hA h1
  obtain ⟨hC, hr'⟩ := hj st' st'' hB h2
  exact ⟨hC, Row.allows_append hr (hg st st' hA h1 ▸ hr')⟩

/-- The frame rule: a fact each allowed memory keeps goes past the code. -/
theorem Triple.frame {P : Prog} {H : Nat → Int → Prop} {V : Int → Prop} {ω : Nat → Int} {fn : Fn} {run : Fn → St → Out}
    {A B : Assn} {is : List Inst} {r : St → Row} {y : Int} {q : Val → Prop} (h : Triple P H V ω fn run A is B r)
    (hv : ¬ V y) (hy : ∀ st, A st → ¬ (r st).May P H st.mem false y) :
    Triple P H V ω fn run (fun st => A st ∧ CellHolds y q st) is (fun st => B st ∧ CellHolds y q st) r :=
  fun st st' ⟨hA, hq⟩ hs =>
    have ⟨hB, hr⟩ := h st st' hA hs
    ⟨⟨hB, Row.keeps_cell hr hv (hy st hA) hq⟩, hr⟩

/-- Without `zeros` in the row, a write into the window may take the string's only 0. -/
theorem Row.zeros_needed : ∃ (P : Prog) (H : Nat → Int → Prop) (V : Int → Prop) (st st' : St),
    (Row.only [.target (.ptr 0 0 1) 0 false]).Allows P H V st.mem st'.mem ∧ st'.reg 0 = st.reg 0 ∧
      (Cond.terminated (.reg 0)).eval st = true ∧ (Cond.terminated (.reg 0)).eval st' = false :=
  ⟨⟨fun _ => .ext (fun _ _ => none) (fun _ => True) fun _ _ => True, fun _ => 0, fun _ => 0⟩, fun _ _ => True, fun _ =>
      False,
    ⟨fun _ => .ptr 0 0 1, fun _ => .int 0, 0⟩, ⟨fun _ => .ptr 0 0 1, fun y => if y = 0 then .int 1 else .int 0, 0⟩,
    ⟨fun y _ hy => by
        have : y ≠ 0 := fun h => hy ⟨_, List.mem_singleton.mpr rfl, fun h => by simp at h, by simp [Val.Meets, h],
            trivial⟩
        simp [this],
     fun y _ hy => by
        have : y ≠ 0 := fun h => hy ⟨_, List.mem_singleton.mpr rfl, fun _ => rfl, by simp [Val.Meets, h], trivial⟩
        simp [this]⟩, rfl, by decide +kernel, by decide +kernel⟩

/-- No fact about a `_Thread_variable` goes past a call, not even one whose row is empty. -/
theorem Row.thread_forgets : ∃ (P : Prog) (H : Nat → Int → Prop) (V : Int → Prop) (st st' : St) (q : Val → Prop),
    (Row.only []).Allows P H V st.mem st'.mem ∧ V 0 ∧ CellHolds 0 q st ∧ ¬ CellHolds 0 q st' :=
  ⟨⟨fun _ => .ext (fun _ _ => none) (fun _ => True) fun _ _ => True, fun _ => 0, fun _ => 0⟩, fun _ _ => True,
    (· = 0), ⟨fun _ => .int 0, fun _ => .int 0, 0⟩, ⟨fun _ => .int 0, fun y => if y = 0 then .int 1 else .int 0, 0⟩,
    (· = .int 0), ⟨fun y hv _ => by simp [hv], fun y hv _ => by simp [hv]⟩, rfl, rfl, by simp [CellHolds]⟩

/-- A string literal is terminated for good: what no step changes keeps its 0, whatever the row says. -/
theorem terminated_of_unchanged {st st' : St} {p : Opd} {x lo hi : Int}
    (hp : p.eval st = .ptr x lo hi) (hp' : p.eval st' = p.eval st)
    (hs : ∀ y, x ≤ y → y < hi → st'.mem y = st.mem y) (ht : (Cond.terminated p).eval st = true) :
    (Cond.terminated p).eval st' = true := by
  simp only [Cond.eval, hp', hp, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at ht ⊢
  obtain ⟨hlo, i, hi_lt, h0⟩ := ht
  exact ⟨hlo, i, hi_lt, (hs _ (by omega) (by omega)).trans h0⟩

end SafeC.BoundsCore
