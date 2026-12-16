-- Each switch of the core's bounds rules is needed (core-language.md, Faults): with it off, the rules accept a
-- program that reaches UB or a failed `check` from a clean start; with every rule on, no certificate and
-- predicates are accepted for it (`rejected`). Each program meets `Described`, `Layout` and `NoRec`.
import SafeC.BoundsCoreSound

namespace SafeC.BoundsCore

def st0 : St := ⟨fun _ => .int 0, fun _ => .int 0, 0⟩

def ω0 : Nat → Int := fun _ => 0

def escNone : Esc := ⟨fun _ _ => False, fun _ => False⟩

/-- A function with no body that writes nothing. -/
def noop : Callee := .ext (fun _ m => some (.int 0, m)) (fun _ => True) (fun _ _ => True)

def noPred : Nat → List Val → Nat → Assn := fun _ _ _ _ => True

theorem st0_clean (P : Prog) {args : List Val} (h : ∀ v ∈ args, ∃ z, v = .int z) : InitClean P st0.mem args :=
  ⟨fun _ _ hm => (hm : False).elim, fun v hv _ hm => by obtain ⟨z, rfl⟩ := h v hv; exact (hm : False).elim⟩

theorem noop_described (P : Prog) (args : List Val) (m : Int → Val) :
    ∃ v m', (fun (_ : List Val) m => some (Val.int 0, m)) args m = some (v, m') ∧ True ∧
      (∀ y, ¬ Reach P args m y → m' y = m y) ∧ (∀ y z, m' y ≠ m y → (m' y).Meets z → Reach P args m z) ∧
      ∀ z, v.Meets z → Reach P args m z :=
  ⟨_, _, rfl, trivial, fun _ _ => rfl, fun _ _ h => absurd rfl h, fun _ h => (h : False).elim⟩

theorem layout_slotless {P : Prog} (h : ∀ f fn, P.fns f = .code fn → fn.nslots = 0) : Layout P :=
  ⟨fun f _ fn _ s _ _ hf _ hc _ => absurd hc.1 (by rw [h f fn hf]; exact Nat.not_lt_zero s),
   fun f fn s _ _ hf hc _ => absurd hc.1 (by rw [h f fn hf]; exact Nat.not_lt_zero s)⟩

theorem Opd.not_derived_none {s : Nat} : ∀ {a : Opd}, ¬ a.Derived escNone s
  | .reg _ => id
  | .lit _ => id

theorem escNone_closed {fn : Fn} (h : ∀ blk ∈ fn.blocks, ∀ i ∈ blk.insts, ∀ r s, i ≠ .slot r s) :
    escNone.Closed fn := by
  intro blk hb
  refine ⟨fun i hi s => ?_, fun s => ?_⟩
  · cases i with
    | slot r s' => exact absurd rfl (h blk hb _ hi r s')
    | op => exact fun h => (h.elim Opd.not_derived_none Opd.not_derived_none).elim
    | narrow => exact id
    | store => exact fun h => absurd h Opd.not_derived_none
    | call => exact fun ⟨_, _, h⟩ => absurd h Opd.not_derived_none
    | _ => trivial
  · cases blk.term with
    | ret => exact fun h => absurd h Opd.not_derived_none
    | _ => trivial

@[simp] theorem St.set_reg (st : St) (r : Nat) (v : Val) (k : Nat) :
    (st.set r v).reg k = if k = r then v else st.reg k := rfl

@[simp] theorem St.set_mem (st : St) (r : Nat) (v : Val) : (st.set r v).mem = st.mem := rfl

/-- `a[p]` for `int a[len]` at global 0, with `p` in register 0. -/
def index : List Inst := [.global 1 0, .op 2 .add (.reg 1) (.reg 0), .load 3 2]

theorem index_ok {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {len : Int} (hg : P.globalPtr 0 = .ptr 0 0 len) :
    OkL R P fn e (fun st => ∃ p, st.reg 0 = .int p ∧ 0 ≤ p ∧ p < len) index fun _ => True :=
  .cons (B := fun st => ∃ p, st.reg 0 = .int p ∧ 0 ≤ p ∧ p < len ∧ st.reg 1 = .ptr 0 0 len)
    (.conseq (fun st ⟨p, h0, h1, h2⟩ => ⟨p, by simp [h0], h1, h2, by simp [hg]⟩) .global fun _ h => h)
  (.cons (B := fun st => ∃ p, st.reg 2 = .ptr p 0 len ∧ 0 ≤ p ∧ p < len)
    (.op fun st ⟨p, h0, h1, h2, h3⟩ _ => ⟨.ptr p 0 len, by simp [Opd.eval, h0, h3, Op.apply], p, by simp, h1, h2⟩)
  (.cons (.load fun st ⟨p, h0, h1, h2⟩ _ => ⟨p, by simp [St.access, h0, h1, h2], trivial⟩) .nil))

/-- One function with no slots at every index, and every global at `[0, len)`. -/
def oneFn (fn : Fn) (len : Int) : Prog := ⟨fun _ => .code fn, fun _ => 0, fun _ => len⟩

theorem oneFn_premises {fn : Fn} {len : Int} (h0 : fn.nslots = 0)
    (hc : ∀ blk ∈ fn.blocks, ∀ r g args, Inst.call r g args ∉ blk.insts) :
    Described (oneFn fn len) ∧ Layout (oneFn fn len) ∧ NoRec (oneFn fn len) fun _ => 0 :=
  ⟨fun _ _ _ _ hf => by simp [oneFn] at hf,
   layout_slotless fun _ _ hf => by simp only [oneFn, Callee.code.injEq] at hf; subst hf; exact h0,
   fun _ _ blk _ _ _ hf hb hi => by
     simp only [oneFn, Callee.code.injEq] at hf; subst hf; exact absurd hi (hc blk hb _ _ _)⟩

/-- `main` at index 0 and `other` at every other index, neither with slots; global `g` is at
`[gAt g, gAt g + gSize g)`. -/
def twoFn (main other : Fn) (gAt gSize : Nat → Int) : Prog :=
  ⟨fun f => if f = 0 then .code main else .code other, gAt, gSize⟩

def rank01 : Nat → Nat := fun f => if f = 0 then 1 else 0

theorem twoFn_premises {main other : Fn} {gAt gSize : Nat → Int} (h0 : main.nslots = 0) (h1 : other.nslots = 0)
    (hm : ∀ blk ∈ main.blocks, ∀ r g args, Inst.call r g args ∈ blk.insts → g ≠ 0)
    (ho : ∀ blk ∈ other.blocks, ∀ r g args, Inst.call r g args ∉ blk.insts) :
    Described (twoFn main other gAt gSize) ∧ Layout (twoFn main other gAt gSize) ∧
      NoRec (twoFn main other gAt gSize) rank01 := by
  refine ⟨fun f _ _ _ hf => ?_, layout_slotless fun f _ hf => ?_, fun f _ blk _ g _ hf hb hi => ?_⟩
  · by_cases hf0 : f = 0 <;> simp [twoFn, hf0] at hf
  · by_cases hf0 : f = 0 <;> simp [twoFn, hf0] at hf <;> subst hf <;> assumption
  · by_cases hf0 : f = 0 <;> simp [twoFn, hf0] at hf <;> subst hf
    · simp [rank01, hf0, hm blk hb _ _ _ hi]
    · exact absurd hi (ho blk hb _ _ _)

/-! ## A `check` is proven from the facts -/

/-- `check(1 < 0)`. -/
def failing : Fn :=
  ⟨0, fun _ => 0, fun _ => 0, 0, [⟨[.check (.lt (.lit 1) (.lit 0))], .ret (.lit 0)⟩], fun _ => True, fun _ _ => True⟩

theorem need_checkProved :
    Checked { Rules.full with checkProved := false } (oneFn failing 0) (fun _ => escNone) noPred ∧
    (run (oneFn failing 0) ω0 2 failing 0 (st0.entry [])).isErr = true ∧
    ∀ esc pred, ¬ Checked Rules.full (oneFn failing 0) esc pred := by
  have hp := oneFn_premises (len := 0) (fn := failing) rfl (by simp [failing])
  refine ⟨fun _ _ hf => ?_, by decide +kernel, rejected hp.1 hp.2.1 hp.2.2 (ω := ω0) (n := 2) (f := 0) rfl
    (args := []) (st := st0) trivial (st0_clean _ (by simp)) (by decide +kernel)⟩
  simp only [oneFn, Callee.code.injEq] at hf; subst hf
  refine ⟨escNone_closed fun blk hb i hi r s => ?_, by decide, fun _ _ _ => trivial, fun args b blk hb => ?_⟩
  · simp [failing] at hb; subst hb; simp at hi; subst hi; simp
  · rcases b with _ | b <;> simp [failing] at hb; subst hb
    exact ⟨_, .cons (.checkUnproved rfl) .nil, Or.inr fun _ _ _ => trivial⟩

/-! ## An edge proves its target's predicate, the edge from a block to itself included -/

/-- `int a[1]; i = -1; head: i++; a[i]; goto head;`, with `i == 0` assumed at `head` on every pass. -/
def spin : Fn :=
  ⟨0, fun _ => 0, fun _ => 0, 0, [⟨.op 0 .add (.reg 0) (.lit 1) :: index, .br 0⟩],
    fun args => args = [.int (-1)], fun _ _ => True⟩

def spinPred : Nat → List Val → Nat → Assn := fun _ _ _ st => st.reg 0 = .int (-1)

theorem need_edgeStable :
    Checked { Rules.full with edgeStable := false } (oneFn spin 1) (fun _ => escNone) spinPred ∧
    (run (oneFn spin 1) ω0 3 spin 0 (st0.entry [.int (-1)])).isErr = true ∧
    ∀ esc pred, ¬ Checked Rules.full (oneFn spin 1) esc pred := by
  have hp := oneFn_premises (len := 1) (fn := spin) rfl (by simp [spin, index])
  refine ⟨fun _ _ hf => ?_, by decide +kernel, rejected hp.1 hp.2.1 hp.2.2 (ω := ω0) (n := 3) (f := 0) rfl
    (args := [.int (-1)]) (st := st0) rfl (st0_clean _ (by simp)) (by decide +kernel)⟩
  simp only [oneFn, Callee.code.injEq] at hf; subst hf
  refine ⟨escNone_closed fun blk hb i hi r s => ?_, by decide, fun args st h => by subst h; rfl,
    fun args b blk hb => ?_⟩
  · simp [spin] at hb; subst hb; simp [index] at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp
  · rcases b with _ | b <;> simp [spin] at hb; subst hb
    refine ⟨_, .cons (.op fun st h _ => ⟨.int 0, ?_, ⟨0, by simp, by decide, by decide⟩⟩) (index_ok rfl),
      Or.inl ⟨rfl, rfl⟩⟩
    simp [spinPred] at h; simp [Opd.eval, h, Op.apply, wrap, M]

/-! ## An `op` is exact in the facts only where they show it does not wrap -/

/-- `int a[4]; if (1 < i) { i = i + 1; if (i < 4) a[i]; }`, with `i + 1` taken as exact: at `i = M - 1` it
wraps to `-M`. -/
def signedWrap : Fn :=
  ⟨0, fun _ => 0, fun _ => 0, 0,
    [⟨[], .condBr (.lt (.lit 1) (.reg 0)) 1 3⟩,
     ⟨[.op 0 .add (.reg 0) (.lit 1)], .condBr (.lt (.reg 0) (.lit 4)) 2 3⟩,
     ⟨index, .ret (.lit 0)⟩,
     ⟨[], .ret (.lit 0)⟩],
    fun args => ∃ z, args = [.int z], fun _ _ => True⟩

def wrapPred : Nat → List Val → Nat → Assn := fun _ _ b st => match b with
  | 0 => ∃ z, st.reg 0 = .int z
  | 1 => ∃ z, st.reg 0 = .int z ∧ 1 < z
  | 2 => ∃ p, st.reg 0 = .int p ∧ 0 ≤ p ∧ p < 4
  | _ => True

theorem need_noWrap :
    Checked { Rules.full with noWrap := false } (oneFn signedWrap 4) (fun _ => escNone) wrapPred ∧
    (run (oneFn signedWrap 4) ω0 4 signedWrap 0 (st0.entry [.int (M - 1)])).isErr = true ∧
    ∀ esc pred, ¬ Checked Rules.full (oneFn signedWrap 4) esc pred := by
  have hp := oneFn_premises (len := 4) (fn := signedWrap) rfl (by simp [signedWrap, index])
  refine ⟨fun _ _ hf => ?_, by decide +kernel, rejected hp.1 hp.2.1 hp.2.2 (ω := ω0) (n := 4) (f := 0) rfl
    (args := [.int (M - 1)]) (st := st0) ⟨_, rfl⟩ (st0_clean _ (by simp)) (by decide +kernel)⟩
  simp only [oneFn, Callee.code.injEq] at hf; subst hf
  refine ⟨escNone_closed fun blk hb i hi r s => ?_, by decide, fun args st ⟨z, h⟩ => by subst h; exact ⟨z, rfl⟩,
    fun args b blk hb => ?_⟩
  · simp [signedWrap] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [index] at hi <;> (try rcases hi with rfl | rfl | rfl) <;> simp_all
  · rcases b with _ | _ | _ | _ | b <;> simp [signedWrap] at hb <;> subst hb
    · refine ⟨_, .nil, Or.inr ⟨by decide, fun st ⟨⟨z, hz⟩, hc⟩ _ => ⟨z, hz, ?_⟩⟩,
        Or.inr ⟨by decide, fun _ _ _ => trivial⟩⟩
      simpa [Cond.eval, Opd.eval, hz, Val.toInt] using hc
    · refine ⟨fun st => ∃ k, st.reg 0 = .int k ∧ 3 ≤ k,
        .cons (.opExact rfl fun st ⟨z, hz, h1⟩ _ => ⟨z, 1, by simp [Opd.eval, hz], rfl, z + 1, by simp, by omega⟩)
          .nil,
        Or.inr ⟨by decide, fun st ⟨⟨k, hk, h3⟩, hc⟩ _ => ⟨k, hk, by omega, ?_⟩⟩,
        Or.inr ⟨by decide, fun _ _ _ => trivial⟩⟩
      simpa [Cond.eval, Opd.eval, hk, Val.toInt] using hc
    · exact ⟨_, index_ok rfl, Or.inr fun _ _ _ => trivial⟩
    · exact ⟨_, .nil, Or.inr fun _ _ _ => trivial⟩

/-! ## A call proves the callee's `_Pre` -/

/-- `void at(int p) _Pre(0 <= p && p < 1) { a[p]; }` with `int a[1]`. -/
def atFn : Fn :=
  ⟨0, fun _ => 0, fun _ => 0, 0, [⟨index, .ret (.lit 0)⟩],
    fun args => ∃ p, args.getD 0 (.int 0) = .int p ∧ 0 ≤ p ∧ p < 1, fun _ _ => True⟩

/-- `at(5);` -/
def callAt : Fn :=
  ⟨0, fun _ => 0, fun _ => 0, 0, [⟨[.call 0 1 [.lit 5]], .ret (.lit 0)⟩], fun _ => True, fun _ _ => True⟩

def atProg : Prog := twoFn callAt atFn (fun _ => 0) (fun _ => 1)

def atPred : Nat → List Val → Nat → Assn := fun f _ _ st => match f with
  | 0 => True
  | _ + 1 => ∃ p, st.reg 0 = .int p ∧ 0 ≤ p ∧ p < 1

theorem need_callProvesPre :
    Checked { Rules.full with callProvesPre := false } atProg (fun _ => escNone) atPred ∧
    (run atProg ω0 3 callAt 0 (st0.entry [])).isErr = true ∧
    ∀ esc pred, ¬ Checked Rules.full atProg esc pred := by
  have hp := twoFn_premises (gAt := fun _ => 0) (gSize := fun _ => 1) (main := callAt) (other := atFn) rfl rfl
    (by simp [callAt]; intros; omega) (by simp [atFn, index])
  refine ⟨fun f _ hf => ?_, by decide +kernel, rejected hp.1 hp.2.1 hp.2.2 (ω := ω0) (n := 3) (f := 0) rfl
    (args := []) (st := st0) trivial (st0_clean _ (by simp)) (by decide +kernel)⟩
  rcases f with _ | f <;> simp only [atProg, twoFn] at hf <;> simp at hf <;> subst hf
  · refine ⟨escNone_closed fun blk hb i hi r s => ?_, by decide, fun _ _ _ => trivial, fun args b blk hb => ?_⟩
    · simp [callAt] at hb; subst hb; simp at hi; subst hi; simp
    · rcases b with _ | b <;> simp [callAt] at hb; subst hb
      exact ⟨fun _ => True, .cons (.call (fun h => absurd h (by decide)) fun _ _ _ _ _ _ _ _ => trivial) .nil,
        Or.inr fun _ _ _ => trivial⟩
  · refine ⟨escNone_closed fun blk hb i hi r s => ?_, by decide, fun args st h => h, fun args b blk hb => ?_⟩
    · simp [atFn] at hb; subst hb; simp [index] at hi; rcases hi with rfl | rfl | rfl <;> simp
    · rcases b with _ | b <;> simp [atFn] at hb; subst hb
      exact ⟨_, index_ok rfl, Or.inr fun _ _ _ => trivial⟩

/-! ## A `ret` proves the function's `_Post` -/

/-- `int five(void) _Post(0 <= return && return < 1) { return 5; }` -/
def five : Fn :=
  ⟨0, fun _ => 0, fun _ => 0, 0, [⟨[], .ret (.lit 5)⟩], fun _ => True,
    fun _ v => ∃ k, v = .int k ∧ 0 ≤ k ∧ k < 1⟩

/-- `int a[1]; x = five(); a[x];` -/
def callFive : Fn :=
  ⟨0, fun _ => 0, fun _ => 0, 0, [⟨.call 0 1 [] :: index, .ret (.lit 0)⟩], fun _ => True, fun _ _ => True⟩

def fiveProg : Prog := twoFn callFive five (fun _ => 0) (fun _ => 1)

theorem need_bodyProvesPost :
    Checked { Rules.full with bodyProvesPost := false } fiveProg (fun _ => escNone) noPred ∧
    (run fiveProg ω0 3 callFive 0 (st0.entry [])).isErr = true ∧
    ∀ esc pred, ¬ Checked Rules.full fiveProg esc pred := by
  have hp := twoFn_premises (gAt := fun _ => 0) (gSize := fun _ => 1) (main := callFive) (other := five) rfl rfl
    (by simp [callFive, index]; intros; omega) (by simp [five])
  refine ⟨fun f _ hf => ?_, by decide +kernel, rejected hp.1 hp.2.1 hp.2.2 (ω := ω0) (n := 3) (f := 0) rfl
    (args := []) (st := st0) trivial (st0_clean _ (by simp)) (by decide +kernel)⟩
  rcases f with _ | f <;> simp only [fiveProg, twoFn] at hf <;> simp at hf <;> subst hf
  · refine ⟨escNone_closed fun blk hb i hi r s => ?_, by decide, fun _ _ _ => trivial, fun args b blk hb => ?_⟩
    · simp [callFive] at hb; subst hb; simp [index] at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp
    · rcases b with _ | b <;> simp [callFive] at hb; subst hb
      refine ⟨_, .cons (.call (fun _ _ _ _ => trivial) fun st m t v _ _ hv _ => ?_) (index_ok rfl),
        Or.inr fun _ _ _ => trivial⟩
      obtain ⟨k, rfl, h0, h1⟩ := hv
      exact ⟨k, by simp, h0, h1⟩
  · refine ⟨escNone_closed fun blk hb i hi r s => ?_, by decide, fun _ _ _ => trivial, fun args b blk hb => ?_⟩
    · simp [five] at hb; subst hb; simp at hi
    · rcases b with _ | b <;> simp [five] at hb; subst hb
      exact ⟨_, .nil, Or.inl rfl⟩

/-! ## Programs with a function with no body -/

/-- `main` at index 0 and, at every other index, a function with no body that runs `impl`. -/
def withLib (main : Fn) (impl : List Val → (Int → Val) → Option (Val × (Int → Val))) (gAt gSize : Nat → Int) :
    Prog :=
  ⟨fun f => if f = 0 then .code main else .ext impl (fun _ => True) (fun _ _ => True), gAt, gSize⟩

theorem withLib_premises {main : Fn} {impl : List Val → (Int → Val) → Option (Val × (Int → Val))}
    {gAt gSize : Nat → Int}
    (hW : ∀ args m, ∃ v m', impl args m = some (v, m') ∧
      (∀ y, ¬ Reach (withLib main impl gAt gSize) args m y → m' y = m y) ∧
      (∀ y z, m' y ≠ m y → (m' y).Meets z → Reach (withLib main impl gAt gSize) args m z) ∧
      ∀ z, v.Meets z → Reach (withLib main impl gAt gSize) args m z)
    (hcell : ∀ s s' y, main.Cell s y → main.Cell s' y → s = s')
    (hglob : ∀ s g y, main.Cell s y → ¬ (withLib main impl gAt gSize).GCell g y)
    (hm : ∀ blk ∈ main.blocks, ∀ r g args, Inst.call r g args ∈ blk.insts → g ≠ 0) :
    Described (withLib main impl gAt gSize) ∧ Layout (withLib main impl gAt gSize) ∧
      NoRec (withLib main impl gAt gSize) rank01 := by
  refine ⟨fun f impl' pre post hf args m _ => ?_, ⟨fun f g fn gn s s' y hf hg hs hs' => ?_,
    fun f fn s g y hf hs => ?_⟩, fun f fn blk r g args hf hb hi => ?_⟩
  · by_cases hf0 : f = 0 <;> simp [withLib, hf0] at hf
    obtain ⟨rfl, rfl, rfl⟩ := hf
    obtain ⟨v, m', h1, h2, h3, h4⟩ := hW args m
    exact ⟨v, m', h1, trivial, h2, h3, h4⟩
  · by_cases hf0 : f = 0 <;> by_cases hg0 : g = 0 <;> simp [withLib, hf0, hg0] at hf hg
    subst hf0 hg0 hf hg; exact ⟨rfl, hcell s s' y hs hs'⟩
  · by_cases hf0 : f = 0 <;> simp [withLib, hf0] at hf
    subst hf; exact hglob s g y hs
  · by_cases hf0 : f = 0 <;> simp [withLib, hf0] at hf
    subst hf hf0; simp [rank01, hm blk hb _ _ _ hi]

/-! ## A store drops every fact whose footprint meets the cells it writes -/

/-- `int a[1]; int *q = a; q = q + 1; *q;`, with the fact `q == a`, on the slot of `q`, kept across the store
`q = q + 1`. -/
def starQ : Fn :=
  ⟨100, fun _ => 0, fun _ => 1, 1,
    [⟨[.slot 0 0, .global 1 0, .store 0 (.reg 1), .load 2 0, .op 3 .add (.reg 2) (.lit 1), .store 0 (.reg 3),
      .load 4 0, .load 5 4], .ret (.lit 0)⟩], fun _ => True, fun _ _ => True⟩

def starQProg : Prog := withLib starQ (fun _ m => some (.int 0, m)) (fun _ => 0) (fun _ => 1)

def escQ : Esc := ⟨fun r s => r = 0 ∧ s = 0, fun _ => False⟩

theorem starQ_premises : Described starQProg ∧ Layout starQProg ∧ NoRec starQProg rank01 :=
  withLib_premises (fun args m => by
      obtain ⟨v, m', h1, _, h2⟩ := noop_described starQProg args m; exact ⟨v, m', h1, h2⟩)
    (fun s s' y h h' => by have := h.1; have := h'.1; simp [starQ] at *; omega)
    (fun s g y h hg => by simp [Fn.Cell, starQ, Prog.GCell, withLib] at h hg; omega)
    (fun blk hb r g args hi => by simp [starQ] at hb; subst hb; simp at hi)

theorem need_storeKills :
    Checked { Rules.full with storeKills := false } starQProg (fun _ => escQ) noPred ∧
    (run starQProg ω0 2 starQ 0 (st0.entry [])).isErr = true ∧
    ∀ esc pred, ¬ Checked Rules.full starQProg esc pred := by
  have hp := starQ_premises
  refine ⟨fun f _ hf => ?_, by decide +kernel, rejected hp.1 hp.2.1 hp.2.2 (ω := ω0) (n := 2) (f := 0) rfl
    (args := []) (st := st0) trivial (st0_clean _ (by simp)) (by decide +kernel)⟩
  by_cases hf0 : f = 0 <;> simp [starQProg, withLib, hf0] at hf
  subst hf
  refine ⟨fun blk hb => ?_, by decide, fun _ _ _ => trivial, fun args b blk hb => ?_⟩
  · simp [starQ] at hb; subst hb
    refine ⟨fun i hi s => ?_, fun s => by simp [Opd.Derived]⟩
    simp at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [escQ, Opd.Derived] <;> omega
  · rcases b with _ | b <;> simp [starQ] at hb; subst hb
    let Q1 : Assn := fun st => st.reg 0 = .ptr 100 100 101
    let Q3 : Assn := fun st => st.reg 0 = .ptr 100 100 101 ∧ st.mem 100 = .ptr 0 0 1
    refine ⟨fun _ => True, ?_, Or.inr fun _ _ _ => trivial⟩
    refine .cons (B := Q1) (.conseq (fun st _ => show Q1 _ by simp [Q1, Fn.slotPtr, starQ]) (.slot (by decide))
      fun _ h => h) ?_
    refine .cons (B := fun st => Q1 st ∧ st.reg 1 = .ptr 0 0 1)
      (.conseq (fun st h => ⟨by simpa [Q1] using h, by simp [Prog.globalPtr, starQProg, withLib]⟩) .global
        fun _ h => h) ?_
    refine .cons (B := Q3) (.store fun st h _ => ⟨100, by simp [St.access, show st.reg 0 = _ from h.1], ?_⟩) ?_
    · simp [Q3, St.store, updI, Opd.eval, h.2]; exact h.1
    refine .cons (B := fun st => Q3 st ∧ st.reg 2 = .ptr 0 0 1)
      (.load fun st h _ => ⟨100, by simp [St.access, h.1], by simp [Q3, h.1, h.2]⟩) ?_
    refine .cons (B := Q3) (.op fun st h _ => ⟨.ptr 1 0 1, by simp [Opd.eval, h.2, Op.apply], by
      simp [Q3, h.1.1, h.1.2]⟩) ?_
    refine .cons (.storeKeeps rfl fun st h _ => by simp [St.access, h.1]) ?_
    refine .cons (B := fun st => st.reg 4 = .ptr 0 0 1)
      (.load fun st h _ => ⟨100, by simp [St.access, h.1], by simp [h.2]⟩) ?_
    exact .cons (.load fun st h _ => ⟨0, by simp [St.access, h], trivial⟩) .nil

/-! ## A call or a store through a pointer may write the escaped slots -/

/-- A function with no body that writes `7` through its one argument. -/
def pokeImpl : List Val → (Int → Val) → Option (Val × (Int → Val)) := fun args m => match args with
  | [.ptr a lo hi] => if lo ≤ a ∧ a < hi then some (.int 0, updI m a (.int 7)) else some (.int 0, m)
  | _ => some (.int 0, m)

/-- `int a[1]; int x = 0; poke(&x); a[x];`, with `x == 0` kept across the call though `x` escapes. -/
def pokeX : Fn :=
  ⟨100, fun _ => 0, fun _ => 1, 1, [⟨.slot 1 0 :: .store 1 (.lit 0) :: .call 2 1 [.reg 1] :: .load 0 1 :: index,
    .ret (.lit 0)⟩], fun _ => True, fun _ _ => True⟩

def pokeXProg : Prog := withLib pokeX pokeImpl (fun _ => 0) (fun _ => 1)

def escX : Esc := ⟨fun r s => (r = 1 ∨ r = 2) ∧ s = 0, fun s => s = 0⟩

/-- `poke` writes only the cell its argument reaches, and writes no pointer. -/
theorem pokeImpl_described (P : Prog) (args : List Val) (m : Int → Val) :
    ∃ v m', pokeImpl args m = some (v, m') ∧ (∀ y, ¬ Reach P args m y → m' y = m y) ∧
      (∀ y z, m' y ≠ m y → (m' y).Meets z → Reach P args m z) ∧ ∀ z, v.Meets z → Reach P args m z := by
  match args with
  | [.ptr a lo hi] =>
    by_cases hin : lo ≤ a ∧ a < hi
    · refine ⟨.int 0, updI m a (.int 7), by simp [pokeImpl, hin], fun y hy => ?_, fun y z hne hz => ?_,
        fun z hz => (hz : False).elim⟩
      · simp only [updI]; split
        · subst_vars; exact absurd (Reach.arg (v := .ptr y lo hi) (List.mem_singleton.2 rfl) hin) hy
        · rfl
      · by_cases hy : y = a
        · subst hy; simp [updI, Val.Meets] at hz
        · simp [updI, hy] at hne
    · exact ⟨.int 0, m, by simp [pokeImpl, hin], fun _ _ => rfl, fun _ _ h => absurd rfl h,
        fun _ h => (h : False).elim⟩
  | [] | [.int _] | .int _ :: _ :: _ | .ptr _ _ _ :: _ :: _ =>
    exact ⟨.int 0, m, rfl, fun _ _ => rfl, fun _ _ h => absurd rfl h, fun _ h => (h : False).elim⟩

theorem pokeX_premises : Described pokeXProg ∧ Layout pokeXProg ∧ NoRec pokeXProg rank01 :=
  withLib_premises (fun args m => pokeImpl_described _ args m)
    (fun s s' y h h' => by have := h.1; have := h'.1; simp [pokeX] at *; omega)
    (fun s g y h hg => by simp [Fn.Cell, pokeX, Prog.GCell, withLib] at h hg; omega)
    (fun blk hb r g args hi => by simp [pokeX, index] at hb hi; subst hb; simp at hi; omega)

theorem need_escapeAsked :
    Checked { Rules.full with escapeAsked := false } pokeXProg (fun _ => escX) noPred ∧
    (run pokeXProg ω0 3 pokeX 0 (st0.entry [])).isErr = true ∧
    ∀ esc pred, ¬ Checked Rules.full pokeXProg esc pred := by
  have hp := pokeX_premises
  refine ⟨fun f _ hf => ?_, by decide +kernel, rejected hp.1 hp.2.1 hp.2.2 (ω := ω0) (n := 3) (f := 0) rfl
    (args := []) (st := st0) trivial (st0_clean _ (by simp)) (by decide +kernel)⟩
  by_cases hf0 : f = 0 <;> simp [pokeXProg, withLib, hf0] at hf
  subst hf
  refine ⟨fun blk hb => ?_, by decide, fun _ _ _ => trivial, fun args b blk hb => ?_⟩
  · simp [pokeX] at hb; subst hb
    refine ⟨fun i hi s => ?_, fun s => by simp [Opd.Derived]⟩
    simp [index] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [escX, Opd.Derived] <;> omega
  · rcases b with _ | b <;> simp [pokeX] at hb; subst hb
    let S1 : Assn := fun st => st.reg 1 = .ptr 100 100 101
    let S2 : Assn := fun st => st.reg 1 = .ptr 100 100 101 ∧ st.mem 100 = .int 0
    refine ⟨fun _ => True, ?_, Or.inr fun _ _ _ => trivial⟩
    refine .cons (B := S1) (.conseq (fun st _ => show S1 _ by simp [S1, Fn.slotPtr, pokeX]) (.slot (by decide))
      fun _ h => h) ?_
    refine .cons (B := S2) (.store fun st h _ => ⟨100, by simp [St.access, S1] at h ⊢; simp [h], ?_⟩) ?_
    · simp [S2, St.store, updI, Opd.eval]; exact h
    refine .cons (B := S2) (.call (fun _ _ _ _ => trivial) fun st m t v h _ _ hag => ?_) ?_
    · have hm := hag (100 : Int) ⟨0, ⟨by decide, by decide, by decide⟩, Or.inl rfl⟩
      simp [S2] at h ⊢; exact ⟨h.1, hm ▸ h.2⟩
    refine .cons (B := fun st => ∃ p, st.reg 0 = .int p ∧ 0 ≤ p ∧ p < 1)
      (.load fun st h _ => ⟨100, by simp [St.access, h.1], 0, by simp [h.2], by decide, by decide⟩) ?_
    exact index_ok (by simp [Prog.globalPtr, pokeXProg, withLib])

/-- `int a[1]; int x = 0; int *p = &x; *p = 7; a[x];` with `p` global 1, and `x == 0` kept across the store
through the copy of `p` loaded back, though `x` escapes. -/
def storeX : Fn :=
  ⟨100, fun _ => 0, fun _ => 1, 1,
    [⟨.slot 4 0 :: .store 4 (.lit 0) :: .global 5 1 :: .store 5 (.reg 4) :: .load 6 5 :: .store 6 (.lit 7) ::
      .load 0 4 :: index, .ret (.lit 0)⟩], fun _ => True, fun _ _ => True⟩

def storeXProg : Prog :=
  withLib storeX (fun _ m => some (.int 0, m)) (fun g => if g = 0 then 0 else 1) (fun _ => 1)

def escS : Esc := ⟨fun r s => r = 4 ∧ s = 0, fun s => s = 0⟩

theorem storeX_premises : Described storeXProg ∧ Layout storeXProg ∧ NoRec storeXProg rank01 :=
  withLib_premises (fun args m => by
      obtain ⟨v, m', h1, _, h2⟩ := noop_described storeXProg args m; exact ⟨v, m', h1, h2⟩)
    (fun s s' y h h' => by have := h.1; have := h'.1; simp [storeX] at *; omega)
    (fun s g y h hg => by simp [Fn.Cell, storeX, Prog.GCell, withLib] at h hg; split at hg <;> omega)
    (fun blk hb r g args hi => by simp [storeX, index] at hb hi; subst hb; simp at hi)

theorem need_escapeAsked_store :
    Checked { Rules.full with escapeAsked := false } storeXProg (fun _ => escS) noPred ∧
    (run storeXProg ω0 2 storeX 0 (st0.entry [])).isErr = true ∧
    ∀ esc pred, ¬ Checked Rules.full storeXProg esc pred := by
  have hp := storeX_premises
  refine ⟨fun f _ hf => ?_, by decide +kernel, rejected hp.1 hp.2.1 hp.2.2 (ω := ω0) (n := 2) (f := 0) rfl
    (args := []) (st := st0) trivial (st0_clean _ (by simp)) (by decide +kernel)⟩
  by_cases hf0 : f = 0 <;> simp [storeXProg, withLib, hf0] at hf
  subst hf
  refine ⟨fun blk hb => ?_, by decide, fun _ _ _ => trivial, fun args b blk hb => ?_⟩
  · simp [storeX] at hb; subst hb
    refine ⟨fun i hi s => ?_, fun s => by simp [Opd.Derived]⟩
    simp [index] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [escS, Opd.Derived] <;> omega
  · rcases b with _ | b <;> simp [storeX] at hb; subst hb
    let S1 : Assn := fun st => st.reg 4 = .ptr 100 100 101
    let S2 : Assn := fun st => st.reg 4 = .ptr 100 100 101 ∧ st.mem 100 = .int 0
    let S3 : Assn := fun st => S2 st ∧ st.reg 5 = .ptr 1 1 2
    let S4 : Assn := fun st => S3 st ∧ st.mem 1 = .ptr 100 100 101
    refine ⟨fun _ => True, ?_, Or.inr fun _ _ _ => trivial⟩
    refine .cons (B := S1) (.conseq (fun st _ => show S1 _ by simp [S1, Fn.slotPtr, storeX]) (.slot (by decide))
      fun _ h => h) ?_
    refine .cons (B := S2) (.store fun st h _ => ⟨100, by simp [St.access, S1] at h ⊢; simp [h], ?_⟩) ?_
    · simp [S2, St.store, updI, Opd.eval]; exact h
    refine .cons (B := S3) (.conseq (fun st h => show S3 _ by
      simp [S3, S2, Prog.globalPtr, storeXProg, withLib]; exact h) .global fun _ h => h) ?_
    refine .cons (B := S4) (.store fun st h _ => ⟨1, by simp [St.access, h.2], ?_⟩) ?_
    · obtain ⟨⟨h4, h100⟩, h5⟩ := h
      simp [S4, S3, S2, St.store, updI, Opd.eval, h4, h5, h100]
    refine .cons (B := S4) (.load fun st h _ => ⟨1, by simp [St.access, h.1.2], by
      simpa [S4, S3, S2] using h⟩) ?_
    refine .cons (B := S2) (.store fun st h hF => ?_) ?_
    · have hmeet : (st.mem 1).Meets 100 := by rw [h.2]; exact ⟨by decide, by decide⟩
      exact ((hF 0 100 ⟨by decide, by decide, by decide⟩ (Or.inl rfl)).1 1 hmeet).elim
    refine .cons (B := fun st => ∃ p, st.reg 0 = .int p ∧ 0 ≤ p ∧ p < 1)
      (.load fun st h _ => ⟨100, by simp [St.access, h.1], 0, by simp [h.2], by decide, by decide⟩) ?_
    exact index_ok (by simp [Prog.globalPtr, storeXProg, withLib])

/-! ## A call writes the memory a pointer may reach -/

/-- A function with no body that writes `7` to global 1, as an atomic store does. -/
def bumpImpl : List Val → (Int → Val) → Option (Val × (Int → Val)) := fun _ m => some (.int 0, updI m 1 (.int 7))

/-- `int a[1]; int x; x = 0; bump(); a[x];` with `x` global 1, and `x == 0` kept across the call. -/
def bumpX : Fn :=
  ⟨0, fun _ => 0, fun _ => 0, 0, [⟨.global 4 1 :: .store 4 (.lit 0) :: .call 5 1 [] :: .load 0 4 :: index,
    .ret (.lit 0)⟩], fun _ => True, fun _ _ => True⟩

def bumpXProg : Prog := withLib bumpX bumpImpl (fun g => g) (fun _ => 1)

theorem bumpX_premises : Described bumpXProg ∧ Layout bumpXProg ∧ NoRec bumpXProg rank01 := by
  refine withLib_premises (fun args m => ?_)
    (fun s s' y h _ => absurd h.1 (Nat.not_lt_zero s))
    (fun s g y h _ => absurd h.1 (Nat.not_lt_zero s))
    (fun blk hb r g args hi => by simp [bumpX, index] at hb hi; subst hb; simp at hi; omega)
  have h1 : Reach bumpXProg args m 1 := .glob (g := 1) (by simp [Prog.GCell, bumpXProg, withLib])
  refine ⟨.int 0, updI m 1 (.int 7), rfl, fun y hy => ?_, fun y z hne hz => ?_, fun z hz => (hz : False).elim⟩
  · simp only [updI]; split
    · subst_vars; exact absurd h1 hy
    · rfl
  · by_cases hy : y = 1
    · subst hy; simp [updI, Val.Meets] at hz
    · simp [updI, hy] at hne

theorem need_callWrites :
    Checked { Rules.full with callWrites := false } bumpXProg (fun _ => escNone) noPred ∧
    (run bumpXProg ω0 3 bumpX 0 (st0.entry [])).isErr = true ∧
    ∀ esc pred, ¬ Checked Rules.full bumpXProg esc pred := by
  have hp := bumpX_premises
  refine ⟨fun f _ hf => ?_, by decide +kernel, rejected hp.1 hp.2.1 hp.2.2 (ω := ω0) (n := 3) (f := 0) rfl
    (args := []) (st := st0) trivial (st0_clean _ (by simp)) (by decide +kernel)⟩
  by_cases hf0 : f = 0 <;> simp [bumpXProg, withLib, hf0] at hf
  subst hf
  refine ⟨escNone_closed fun blk hb i hi r s => ?_, by decide, fun _ _ _ => trivial, fun args b blk hb => ?_⟩
  · simp [bumpX] at hb; subst hb; simp [index] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rcases b with _ | b <;> simp [bumpX] at hb; subst hb
    let T1 : Assn := fun st => st.reg 4 = .ptr 1 1 2
    let T2 : Assn := fun st => st.reg 4 = .ptr 1 1 2 ∧ st.mem 1 = .int 0
    refine ⟨fun _ => True, ?_, Or.inr fun _ _ _ => trivial⟩
    refine .cons (B := T1) (.conseq (fun st _ => show T1 _ by simp [T1, Prog.globalPtr, bumpXProg, withLib]) .global
      fun _ h => h) ?_
    refine .cons (B := T2) (.store fun st h _ => ⟨1, by simp [St.access, T1] at h ⊢; simp [h], ?_⟩) ?_
    · simp [T2, St.store, updI, Opd.eval]; exact h
    refine .cons (B := T2) (.call (fun _ _ _ _ => trivial) fun st m t v h _ _ hag => ?_) ?_
    · have hm : m = st.mem := hag
      subst hm; simp [T2] at h ⊢; exact h
    refine .cons (B := fun st => ∃ p, st.reg 0 = .int p ∧ 0 ≤ p ∧ p < 1)
      (.load fun st h _ => ⟨1, by simp [St.access, h.1], 0, by simp [h.2], by decide, by decide⟩) ?_
    exact index_ok (by simp [Prog.globalPtr, bumpXProg, withLib])

end SafeC.BoundsCore
