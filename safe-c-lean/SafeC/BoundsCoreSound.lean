-- Soundness of the static bounds rules over the core (core-language.md, Design 2): a program `Checked` under the
-- full rules, started with memory and arguments that reach only the globals, ends in no UB and no failed `check`,
-- and each `ret` meets the function's `_Post`. The invariant carried beside the facts, as Bounds.lean's `Inv`:
-- no cell holds a pointer that reaches a kept cell (a cell of a slot its function's certificate does not mark
-- escaped); the running function's registers reach only its own kept cells, and only where the certificate
-- derives them; and a run writes no kept cell of a function ranked above it. `Fence` follows from the first two.
import SafeC.BoundsCore

namespace SafeC.BoundsCore

/-- Cell `y` is a cell of slot `s` of function `h`, and `h`'s certificate does not mark `s` escaped. -/
def Kept (P : Prog) (esc : Nat → Esc) (h s : Nat) (y : Int) : Prop :=
  ∃ hn, P.fns h = .code hn ∧ hn.Cell s y ∧ ¬ (esc h).E s

/-- `v` reaches no kept cell. -/
def Clean (P : Prog) (esc : Nat → Esc) (v : Val) : Prop := ∀ h s y, Kept P esc h s y → ¬ v.Meets y

/-- No cell of `m` holds a pointer that reaches a kept cell. -/
def MemClean (P : Prog) (esc : Nat → Esc) (m : Int → Val) : Prop := ∀ x, Clean P esc (m x)

/-- A register of function `f` reaches a kept cell only of `f`'s own slot `s`, and only where `D r s`. -/
def RegOk (P : Prog) (esc : Nat → Esc) (f : Nat) (st : St) : Prop :=
  ∀ r h s y, Kept P esc h s y → (st.reg r).Meets y → h = f ∧ (esc f).D r s

/-- From `m` to `m'`, no kept cell of a function ranked above `ρ` changed. -/
def Frame (P : Prog) (esc : Nat → Esc) (rank : Nat → Nat) (ρ : Nat) (m m' : Int → Val) : Prop :=
  ∀ h s y, Kept P esc h s y → ρ < rank h → m' y = m y

/-- What a run may end in: `Q` when it goes on, `V` when it returns; never UB or a failed `check`. -/
def Out.Good (Q : St → Prop) (V : St → Val → Prop) : Out → Prop
  | .ok st => Q st
  | .ret st v => V st v
  | .ub => False
  | .fail => False
  | _ => True

/-- What the run of function `f` with arguments `args`, entered with memory `m`, may end in. -/
def Returns (P : Prog) (esc : Nat → Esc) (rank : Nat → Nat) (f : Nat) (fn : Fn) (args : List Val)
    (m : Int → Val) : Out → Prop :=
  Out.Good (fun _ => False) fun st' v =>
    fn.post args v ∧ MemClean P esc st'.mem ∧ Clean P esc v ∧ Frame P esc rank (rank f) m st'.mem

theorem Out.Good.mono {Q Q' : St → Prop} {V V' : St → Val → Prop} (hQ : ∀ st, Q st → Q' st)
    (hV : ∀ st v, V st v → V' st v) : ∀ {o : Out}, o.Good Q V → o.Good Q' V'
  | .ok st, h => hQ st h
  | .ret st v, h => hV st v h
  | .ub, h => h
  | .fail, h => h
  | .trust, _ => trivial
  | .outOfFuel, _ => trivial

theorem Out.Good.then {Q Q' : St → Prop} {V : St → Val → Prop} {o : Out} {k : St → Out}
    (ho : o.Good Q fun _ _ => False) (hk : ∀ st, Q st → (k st).Good Q' V) : (o.then k).Good Q' V := by
  cases o with
  | ok st => exact hk st ho
  | ret _ _ => exact ho.elim
  | ub => exact ho.elim
  | fail => exact ho.elim
  | trust => trivial
  | outOfFuel => trivial

section
variable {P : Prog} {esc : Nat → Esc} {rank : Nat → Nat}

theorem Frame.refl {ρ : Nat} {m : Int → Val} : Frame P esc rank ρ m m := fun _ _ _ _ _ => rfl

theorem Frame.trans {ρ : Nat} {m₁ m₂ m₃ : Int → Val} (h₁ : Frame P esc rank ρ m₁ m₂)
    (h₂ : Frame P esc rank ρ m₂ m₃) : Frame P esc rank ρ m₁ m₃ :=
  fun h s y hk hρ => (h₂ h s y hk hρ).trans (h₁ h s y hk hρ)

theorem Frame.mono {ρ ρ' : Nat} {m m' : Int → Val} (hρ : ρ ≤ ρ') (h : Frame P esc rank ρ m m') :
    Frame P esc rank ρ' m m' :=
  fun h' s y hk hr => h h' s y hk (Nat.lt_of_le_of_lt hρ hr)

theorem RegOk.set {f : Nat} {st : St} {r : Nat} {v : Val} (hst : RegOk P esc f st)
    (hv : ∀ h s y, Kept P esc h s y → v.Meets y → h = f ∧ (esc f).D r s) : RegOk P esc f (st.set r v) := by
  intro r' h s y hk hm
  simp only [St.set, upd] at hm
  split at hm
  · subst_vars; exact hv h s y hk hm
  · exact hst r' h s y hk hm

theorem RegOk.setClean {f : Nat} {st : St} {r : Nat} {v : Val} (hst : RegOk P esc f st) (hv : Clean P esc v) :
    RegOk P esc f (st.set r v) :=
  hst.set fun h s y hk hm => absurd hm (hv h s y hk)

theorem RegOk.opd {f h s : Nat} {y : Int} {st : St} (hst : RegOk P esc f st) (hk : Kept P esc h s y) :
    ∀ {a : Opd}, (a.eval st).Meets y → h = f ∧ a.Derived (esc f) s
  | .reg r, hm => hst r h s y hk hm
  | .lit _, hm => (hm : False).elim

theorem RegOk.args {f : Nat} {st : St} {args : List Opd} (hst : RegOk P esc f st)
    (hcl : ∀ s, (∃ a ∈ args, a.Derived (esc f) s) → (esc f).E s) :
    ∀ v ∈ args.map (·.eval st), Clean P esc v := by
  intro v hv h s y hk hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
  obtain ⟨rfl, hd⟩ := hst.opd hk hm
  obtain ⟨_, _, _, hE⟩ := hk
  exact hE (hcl s ⟨a, ha, hd⟩)

theorem RegOk.entry {g : Nat} {st : St} {args : List Val} (hargs : ∀ v ∈ args, Clean P esc v) :
    RegOk P esc g (st.entry args) := by
  intro r h s y hk hm
  change (args.getD r (.int 0)).Meets y at hm
  rw [List.getD_eq_getElem?_getD] at hm
  cases hr : args[r]? with
  | none => rw [hr] at hm; exact (hm : False).elim
  | some v => rw [hr] at hm; exact absurd hm (hargs v (List.mem_of_getElem? hr) h s y hk)

theorem fence {f : Nat} {fn : Fn} {st : St} (hf : P.fns f = .code fn) (hm : MemClean P esc st.mem)
    (hr : RegOk P esc f st) : Fence fn (esc f) true st := by
  intro s y hc he
  have hk : Kept P esc f s y := ⟨fn, hf, hc, he.resolve_left (by decide)⟩
  exact ⟨fun x hx => hm x f s y hk hx, fun r hD hx => hD (hr r f s y hk hx).2⟩

theorem St.access_meets {st : St} {a : Nat} {x : Int} (h : st.access a = some x) : (st.reg a).Meets x := by
  unfold St.access at h
  split at h
  · rename_i heq
    split at h
    · cases h; rw [heq]; simpa [Val.Meets]
    · cases h
  · cases h

theorem Op.apply_meets {o : Op} {a b v : Val} {y : Int} (h : o.apply a b = some v) (hm : v.Meets y) : a.Meets y := by
  cases o <;> cases a <;> cases b <;> simp only [Op.apply] at h <;> (try split at h) <;> cases h <;>
    simp_all [Val.Meets]

theorem reach_kept (hL : Layout P) {args : List Val} {m : Int → Val} (hargs : ∀ v ∈ args, Clean P esc v)
    (hm : MemClean P esc m) {y : Int} (hy : Reach P args m y) : ∀ h s, ¬ Kept P esc h s y := by
  induction hy with
  | arg hv hmeet => intro h s hk; exact hargs _ hv h s _ hk hmeet
  | glob hg => intro h s ⟨hn, hh, hc, _⟩; exact hL.2 h hn s _ _ hh hc hg
  | mem _ hmeet _ => intro h s hk; exact hm _ h s _ hk hmeet

/-- One instruction, from its facts and the invariant, ends with its facts after and the invariant, given that
each call of a function with a body ends as `Returns` says. -/
theorem sound_step (hW : Described P) (hL : Layout P) (hN : NoRec P rank) (ω : Nat → Int)
    {run' : Fn → St → Out}
    (hR : ∀ g gn, P.fns g = .code gn → ∀ args (st : St), gn.pre args → MemClean P esc st.mem →
      (∀ v ∈ args, Clean P esc v) → Returns P esc rank g gn args st.mem (run' gn (st.entry args)))
    {f : Nat} {fn : Fn} (hf : P.fns f = .code fn) (hcl : (esc f).Closed fn) {blk : Block} (hb : blk ∈ fn.blocks) :
    ∀ {A i B}, OkI Rules.full P fn (esc f) A i B → i ∈ blk.insts → ∀ st, A st → MemClean P esc st.mem →
      RegOk P esc f st → (step P ω fn run' st i).Good
        (fun st' => B st' ∧ MemClean P esc st'.mem ∧ RegOk P esc f st' ∧ Frame P esc rank (rank f) st.mem st'.mem)
        fun _ _ => False := by
  intro A i B h
  induction h with
  | op hB =>
    intro hi st hA hm hr
    obtain ⟨v, hv, hBv⟩ := hB st hA (fence hf hm hr)
    simp only [step, hv]
    refine ⟨hBv, hm, hr.set fun h s y hk hmv => ?_, Frame.refl⟩
    obtain ⟨rfl, hd⟩ := hr.opd hk (Op.apply_meets hv hmv)
    exact ⟨rfl, (hcl blk hb).1 _ hi s (Or.inl hd)⟩
  | opExact h => exact absurd h (by decide)
  | narrow hB =>
    intro hi st hA hm hr
    rcases hB st hA (fence hf hm hr) with ⟨x, lo, hi', k, hp, hn, h0, h1, h2, hBv⟩ | ⟨k, hp, hn, hBv⟩
    · simp only [step, hp, hn, h0, h1, h2, and_self, ↓reduceIte]
      refine ⟨hBv, hm, hr.set fun h s y hk hmv => ?_, Frame.refl⟩
      obtain ⟨hy0, hy1⟩ := hmv
      obtain ⟨rfl, hd⟩ := hr _ h s y hk (by rw [hp]; exact ⟨by omega, by omega⟩)
      exact ⟨rfl, (hcl blk hb).1 _ hi s hd⟩
    · simp only [step, hp, hn, ↓reduceIte]
      exact ⟨hBv, hm, hr.setClean fun _ _ _ _ hmv => hmv, Frame.refl⟩
  | load hB =>
    intro hi st hA hm hr
    obtain ⟨x, hx, hBv⟩ := hB st hA (fence hf hm hr)
    simp only [step, hx]
    exact ⟨hBv, hm, hr.setClean (hm x), Frame.refl⟩
  | store hB =>
    intro hi st hA hm hr
    obtain ⟨x, hx, hBv⟩ := hB st hA (fence hf hm hr)
    simp only [step, hx]
    refine ⟨hBv, fun x' => ?_, hr, fun h s y hk hρ => ?_⟩
    · simp only [St.store, updI]
      split
      · intro h s y hk hmv
        obtain ⟨rfl, hd⟩ := hr.opd hk hmv
        obtain ⟨_, _, _, hE⟩ := hk
        exact hE ((hcl blk hb).1 _ hi s hd)
      · exact hm x'
    · simp only [St.store, updI]
      split
      · subst_vars
        obtain ⟨rfl, _⟩ := hr _ h s _ hk (St.access_meets hx)
        exact absurd hρ (Nat.lt_irrefl _)
      · rfl
  | storeKeeps h => exact absurd h (by decide)
  | slot hs =>
    intro hi st hA hm hr
    refine ⟨hA, hm, hr.set fun h s' y hk hmv => ?_, Frame.refl⟩
    obtain ⟨hn, hh, hc, _⟩ := hk
    obtain ⟨rfl, rfl⟩ := hL.1 _ _ _ _ _ _ y hf hh ⟨hs, hmv.1, hmv.2⟩ hc
    exact ⟨rfl, (hcl blk hb).1 _ hi _ rfl⟩
  | global =>
    intro hi st hA hm hr
    refine ⟨hA, hm, hr.set fun h s y hk hmv => ?_, Frame.refl⟩
    obtain ⟨hn, hh, hc, _⟩ := hk
    exact (hL.2 h hn s _ y hh hc hmv).elim
  | havoc =>
    intro hi st hA hm hr
    exact ⟨hA _, hm, hr.setClean fun _ _ _ _ hmv => hmv, Frame.refl⟩
  | length hB =>
    intro hi st hA hm hr
    obtain ⟨x, lo, hi', hp, hBv⟩ := hB st hA (fence hf hm hr)
    simp only [step, hp]
    exact ⟨hBv, hm, hr.setClean fun _ _ _ _ hmv => hmv, Frame.refl⟩
  | call hpre hpost =>
    rename_i g _ r args
    intro hi st hA hm hr
    have hF := fence hf hm hr
    have hargs := hr.args fun s => (hcl blk hb).1 _ hi s
    have hrank := hN f fn blk r g args hf hb hi
    have hp := hpre rfl st hA hF
    simp only [step]
    split
    · rename_i gn hg
      rw [hg] at hp hpost
      have hret := hR g gn hg _ st hp hm hargs
      generalize run' gn (st.entry (args.map (·.eval st))) = o at hret ⊢
      cases o with
      | ret st' v =>
        obtain ⟨hpo, hm', hv, hF'⟩ := hret
        refine ⟨hpost st st'.mem st'.t v hA hF hpo ?_, hm', hr.setClean hv, hF'.mono (Nat.le_of_lt hrank)⟩
        intro y ⟨s, hc, he⟩
        exact hF' f s y ⟨fn, hf, hc, he.resolve_left (by decide)⟩ hrank
      | ok _ => exact hret.elim
      | ub => exact hret.elim
      | fail => exact hret.elim
      | trust => trivial
      | outOfFuel => trivial
    · rename_i impl pre post hg
      rw [hg] at hp hpost
      obtain ⟨v, m', himpl, hpo, hun, hnew, hv⟩ := hW g impl pre post hg _ st.mem hp
      have hreach := fun {y} (hy : Reach P (args.map (·.eval st)) st.mem y) => reach_kept hL hargs hm hy
      simp only [himpl]
      refine ⟨hpost st m' st.t v hA hF hpo ?_, fun x => ?_, hr.setClean fun h s y hk hmv => hreach (hv y hmv) h s hk,
        fun h s y hk _ => hun y fun hy => hreach hy h s hk⟩
      · intro y ⟨s, hc, he⟩
        exact hun y fun hy => hreach hy f s ⟨fn, hf, hc, he.resolve_left (by decide)⟩
      · intro h s y hk hmv
        by_cases hx : m' x = st.mem x
        · change (m' x).Meets y at hmv; rw [hx] at hmv; exact hm x h s y hk hmv
        · exact hreach (hnew x y hx hmv) h s hk
  | assume =>
    intro hi st hA hm hr
    simp only [step]
    split
    · exact ⟨⟨hA, by assumption⟩, hm, hr, Frame.refl⟩
    · trivial
  | check hc =>
    intro hi st hA hm hr
    simp only [step, hc st hA (fence hf hm hr), ↓reduceIte]
    exact ⟨hA, hm, hr, Frame.refl⟩
  | checkUnproved h => exact absurd h (by decide)
  | conseq hA' _ hB' ih =>
    intro hi st hA hm hr
    exact Out.Good.mono (fun _ h => ⟨hB' _ h.1, h.2⟩) (fun _ _ h => h) (ih hi st (hA' st hA) hm hr)

theorem sound_steps (hW : Described P) (hL : Layout P) (hN : NoRec P rank) (ω : Nat → Int)
    {run' : Fn → St → Out}
    (hR : ∀ g gn, P.fns g = .code gn → ∀ args (st : St), gn.pre args → MemClean P esc st.mem →
      (∀ v ∈ args, Clean P esc v) → Returns P esc rank g gn args st.mem (run' gn (st.entry args)))
    {f : Nat} {fn : Fn} (hf : P.fns f = .code fn) (hcl : (esc f).Closed fn) {blk : Block} (hb : blk ∈ fn.blocks) :
    ∀ {A is C}, OkL Rules.full P fn (esc f) A is C → (∀ i ∈ is, i ∈ blk.insts) → ∀ st, A st →
      MemClean P esc st.mem → RegOk P esc f st → (steps P ω fn run' is st).Good
        (fun st' => C st' ∧ MemClean P esc st'.mem ∧ RegOk P esc f st' ∧ Frame P esc rank (rank f) st.mem st'.mem)
        fun _ _ => False := by
  intro A is C h
  induction h with
  | nil => intro _ st hA hm hr; exact ⟨hA, hm, hr, Frame.refl⟩
  | cons hi _ ih =>
    intro his st hA hm hr
    refine Out.Good.then (sound_step hW hL hN ω hR hf hcl hb hi (his _ List.mem_cons_self) st hA hm hr)
      fun st' ⟨hB, hm', hr', hF⟩ => ?_
    exact Out.Good.mono (fun _ h => ⟨h.1, h.2.1, h.2.2.1, hF.trans h.2.2.2⟩) (fun _ _ h => h)
      (ih (fun i h => his i (List.mem_cons_of_mem _ h)) st' hB hm' hr')

/-- The strengthened statement: a run of any accepted function from any block, in a state with the block's
predicate and the invariant, ends as `Returns` says. -/
theorem sound_run {pred : Nat → List Val → Nat → Assn} (hC : Checked Rules.full P esc pred) (hW : Described P)
    (hL : Layout P) (hN : NoRec P rank) (ω : Nat → Int) :
    ∀ (fuel f : Nat) (fn : Fn), P.fns f = .code fn → ∀ args b (st : St), b < fn.blocks.length →
      pred f args b st → MemClean P esc st.mem → RegOk P esc f st →
      Returns P esc rank f fn args st.mem (run P ω fuel fn b st) := by
  intro fuel
  induction fuel with
  | zero => intros; trivial
  | succ n ih =>
    intro f fn hf args b st hbl hp hm hr
    obtain ⟨hcl, _, _, hblocks⟩ := hC f fn hf
    have hblk : fn.blocks[b]? = some fn.blocks[b] := List.getElem?_eq_getElem hbl
    obtain ⟨A, hA, hT⟩ := hblocks args b _ hblk
    have hb : fn.blocks[b] ∈ fn.blocks := List.getElem_mem hbl
    have hR : ∀ g gn, P.fns g = .code gn → ∀ args (st : St), gn.pre args → MemClean P esc st.mem →
        (∀ v ∈ args, Clean P esc v) → Returns P esc rank g gn args st.mem (run P ω n gn 0 (st.entry args)) :=
      fun g gn hg args st hpre hm hargs =>
        have ⟨_, h0, hentry, _⟩ := hC g gn hg
        ih g gn hg args 0 (st.entry args) h0 (hentry args st hpre) hm (RegOk.entry hargs)
    simp only [run, hblk]
    refine Out.Good.then (sound_steps hW hL hN ω hR hf hcl hb hA (fun _ h => h) st hp hm hr)
      fun st' ⟨hC', hm', hr', hF⟩ => ?_
    have hF' := fence hf hm' hr'
    have hnext : ∀ b' (A' : Assn), A' st' → Edge Rules.full fn (esc f) (pred f args) b b' A' →
        Returns P esc rank f fn args st.mem (run P ω n fn b' st') := by
      intro b' A' hA' he
      obtain ⟨hfalse, _⟩ | ⟨hbl', hpred⟩ := he
      · exact absurd hfalse (by decide)
      · exact Out.Good.mono (fun _ h => h) (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, hF.trans h.2.2.2⟩)
          (ih f fn hf args b' st' hbl' (hpred st' hA' hF') hm' hr')
    split
    · rename_i b' hterm
      rw [hterm] at hT
      exact hnext b' A hC' hT
    · rename_i c t e hterm
      rw [hterm] at hT
      obtain ⟨ht, he⟩ := hT
      cases hc : c.eval st'
      · exact hnext e _ ⟨hC', hc⟩ he
      · exact hnext t _ ⟨hC', hc⟩ ht
    · rename_i v hterm
      rw [hterm] at hT
      have hpost := hT.resolve_left (by decide) st' hC' hF'
      refine ⟨hpost, hm', fun h s y hk hmv => ?_, hF⟩
      obtain ⟨rfl, hd⟩ := hr'.opd hk hmv
      obtain ⟨_, _, _, hE⟩ := hk
      have := (hcl _ hb).2 s
      rw [hterm] at this
      exact hE (this hd)

end

/-- Slice 1's main theorem: an accepted program, started under `_Pre` with memory and arguments that reach only
the globals, ends in no UB and no failed `check`, and a `ret` meets the function's `_Post`. -/
theorem bounds_sound {P : Prog} {esc : Nat → Esc} {pred : Nat → List Val → Nat → Assn} {rank : Nat → Nat}
    (hC : Checked Rules.full P esc pred) (hW : Described P) (hL : Layout P) (hN : NoRec P rank)
    (ω : Nat → Int) (n f : Nat) (fn : Fn) (hf : P.fns f = .code fn) (args : List Val) (st : St)
    (hpre : fn.pre args) (hclean : InitClean P st.mem args) :
    (run P ω n fn 0 (st.entry args)).Safe (fn.post args) := by
  have hm : MemClean P esc st.mem := fun x h s y ⟨hn, hh, hc, _⟩ hx =>
    have ⟨g, hg⟩ := hclean.1 x y hx
    hL.2 h hn s g y hh hc hg
  have hargs : ∀ v ∈ args, Clean P esc v := fun v hv h s y ⟨hn, hh, hc, _⟩ hx =>
    have ⟨g, hg⟩ := hclean.2 v hv y hx
    hL.2 h hn s g y hh hc hg
  have ⟨_, h0, hentry, _⟩ := hC f fn hf
  have := sound_run hC hW hL hN ω n f fn hf args 0 (st.entry args) h0 (hentry args st hpre) hm (RegOk.entry hargs)
  revert this
  cases run P ω n fn 0 (st.entry args) with
  | ret _ v => exact fun h => h.1
  | ok _ => exact fun h => h.elim
  | ub => exact fun h => h.elim
  | fail => exact fun h => h.elim
  | trust => exact fun _ => trivial
  | outOfFuel => exact fun _ => trivial

def Out.isErr : Out → Bool
  | .ub => true
  | .fail => true
  | _ => false

/-- A program whose run from a clean start under `_Pre` reaches UB or a failed `check` has no certificate and
predicates that the full rules accept. -/
theorem rejected {P : Prog} {rank : Nat → Nat} (hW : Described P) (hL : Layout P) (hN : NoRec P rank)
    {ω : Nat → Int} {n f : Nat} {fn : Fn} (hf : P.fns f = .code fn) {args : List Val} {st : St}
    (hpre : fn.pre args) (hclean : InitClean P st.mem args) (herr : (run P ω n fn 0 (st.entry args)).isErr = true)
    (esc : Nat → Esc) (pred : Nat → List Val → Nat → Assn) : ¬ Checked Rules.full P esc pred := fun hC => by
  have := bounds_sound hC hW hL hN ω n f fn hf args st hpre hclean
  revert this herr
  cases run P ω n fn 0 (st.entry args) <;> simp [Out.Safe, Out.isErr]

end SafeC.BoundsCore
