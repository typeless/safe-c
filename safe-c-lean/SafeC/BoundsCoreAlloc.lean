-- The allocator as code in the core (core-language.md, Slices): globals `room` (global 0, one cell) and `arena`
-- (global 1, `N = 16` cells). `alloc(n)`, for `0 <= n <= room <= N`, returns `narrow(arena + (N - room), n)` and
-- stores `room - n`; otherwise it branches to a block that branches to itself. Its `_Post`: the result is a
-- pointer at `x` with bounds `[x, x + n)`. A client calls it with `n = 4` and loads element 2. The full rules
-- accept both, so `bounds_sound` holds of the client.
import SafeC.BoundsCoreHoles

namespace SafeC.BoundsCore

/-- `alloc(n)`, with `n` in register 0. A loaded value may be a pointer, and an `op` with a pointer second is UB,
so the allocator compares the loaded `room` and never computes with it: it counts `j` down from `N` to `room`
and `k = N - j` up from 0. -/
def alloc : Fn :=
  ⟨0, fun _ => 0, fun _ => 0, 0,
    [⟨[.global 1 0, .load 2 1, .global 3 1], .condBr (.lt (.reg 0) (.lit 0)) 5 1⟩,
     ⟨[], .condBr (.lt (.reg 2) (.reg 0)) 5 2⟩,
     ⟨[.op 4 .add (.lit 16) (.lit 0), .op 5 .add (.lit 0) (.lit 0)], .condBr (.lt (.lit 16) (.reg 2)) 5 3⟩,
     ⟨[], .condBr (.lt (.reg 2) (.reg 4)) 4 6⟩,
     ⟨[.op 4 .sub (.reg 4) (.lit 1), .op 5 .add (.reg 5) (.lit 1)], .br 3⟩,
     ⟨[], .br 5⟩,
     ⟨[.op 6 .add (.reg 3) (.reg 5), .narrow 7 6 (.reg 0), .op 8 .sub (.reg 4) (.reg 0), .store 1 (.reg 8)],
      .ret (.reg 7)⟩],
    fun args => ∃ n, args.getD 0 (.int 0) = .int n,
    fun args v => ∃ x n, args.getD 0 (.int 0) = .int n ∧ v = .ptr x x (x + n)⟩

/-- `p = alloc(4); p[2];` -/
def client : Fn :=
  ⟨0, fun _ => 0, fun _ => 0, 0, [⟨[.call 0 1 [.lit 4], .op 1 .add (.reg 0) (.lit 2), .load 2 1], .ret (.lit 0)⟩],
    fun _ => True, fun _ _ => True⟩

def allocProg : Prog := twoFn client alloc (fun g => g) (fun g => if g = 1 then 16 else 1)

/-- In `alloc`: `n` is the argument, and registers 1 and 3 hold `room` and `arena`. -/
def AllocBase (args : List Val) (n : Int) (st : St) : Prop :=
  args.getD 0 (.int 0) = .int n ∧ st.reg 0 = .int n ∧ st.reg 1 = .ptr 0 0 1 ∧ st.reg 3 = .ptr 1 1 17

/-- At the loop's head: `0 <= n <= room <= j <= N` and `j + k = N`. -/
def AllocLoop (args : List Val) (st : St) (n j k : Int) : Prop :=
  AllocBase args n st ∧ 0 ≤ n ∧ n ≤ (st.reg 2).toInt ∧ (st.reg 2).toInt ≤ j ∧ j ≤ 16 ∧ j + k = 16 ∧
    st.reg 4 = .int j ∧ st.reg 5 = .int k

def allocPred : Nat → List Val → Nat → Assn := fun f args b st => match f, b with
  | 0, _ => True
  | _ + 1, 0 => ∃ n, args.getD 0 (.int 0) = .int n ∧ st.reg 0 = .int n
  | _ + 1, 1 => ∃ n, AllocBase args n st ∧ 0 ≤ n
  | _ + 1, 2 => ∃ n, AllocBase args n st ∧ 0 ≤ n ∧ n ≤ (st.reg 2).toInt
  | _ + 1, 3 => ∃ n j k, AllocLoop args st n j k
  | _ + 1, 4 => ∃ n j k, AllocLoop args st n j k ∧ (st.reg 2).toInt < j
  | _ + 1, 6 => ∃ n j k, AllocBase args n st ∧ 0 ≤ n ∧ n ≤ j ∧ j ≤ 16 ∧ j + k = 16 ∧ st.reg 4 = .int j ∧
      st.reg 5 = .int k
  | _ + 1, _ => True

@[simp] theorem Val.toInt_int (z : Int) : (Val.int z).toInt = z := rfl

theorem wrap_small {z : Int} (h0 : -M ≤ z) (h1 : z < M) : wrap z = z := by
  simp only [wrap, M] at *; omega

theorem allocProg_premises : Described allocProg ∧ Layout allocProg ∧ NoRec allocProg rank01 :=
  twoFn_premises rfl rfl (by simp [client]; intros; omega) (by simp [alloc])

theorem alloc_ok (f : Nat) : FnOk Rules.full allocProg alloc escNone (allocPred (f + 1)) := by
  refine ⟨escNone_closed fun blk hb i hi r s => ?_, by decide, fun args st ⟨n, h⟩ => ⟨n, h, h⟩,
    fun args b blk hb => ?_⟩
  · simp [alloc] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hi <;>
      (try rcases hi with rfl | rfl | rfl | rfl) <;> simp_all
  · rcases b with _ | _ | _ | _ | _ | _ | _ | b <;> simp [alloc] at hb <;> subst hb
    · refine ⟨fun st => ∃ n, AllocBase args n st, ?_, Or.inr ⟨by decide, fun _ _ _ => trivial⟩,
        Or.inr ⟨by decide, fun st ⟨⟨n, hB⟩, hc⟩ _ => ⟨n, hB, ?_⟩⟩⟩
      · refine .cons (B := fun st => ∃ n, args.getD 0 (.int 0) = .int n ∧ st.reg 0 = .int n ∧
            st.reg 1 = .ptr 0 0 1)
          (.conseq (fun st ⟨n, ha, h0⟩ => ⟨n, ha, by simp [h0], by simp [Prog.globalPtr, allocProg, twoFn]⟩)
            .global fun _ h => h) ?_
        refine .cons (B := fun st => ∃ n, args.getD 0 (.int 0) = .int n ∧ st.reg 0 = .int n ∧
            st.reg 1 = .ptr 0 0 1) (.load fun st ⟨n, ha, h0, h1⟩ _ => ⟨0, by simp [St.access, h1], n, ha, by simp [h0],
          by simp [h1]⟩) ?_
        exact .cons (.conseq (fun st ⟨n, ha, h0, h1⟩ => ⟨n, ha, by simp [h0], by simp [h1],
          by simp [Prog.globalPtr, allocProg, twoFn]⟩) .global fun _ h => h) .nil
      · simp [Cond.eval, Opd.eval, hB.2.1, ] at hc; omega
    · refine ⟨_, .nil, Or.inr ⟨by decide, fun _ _ _ => trivial⟩,
        Or.inr ⟨by decide, fun st ⟨⟨n, hB, h0⟩, hc⟩ _ => ⟨n, hB, h0, ?_⟩⟩⟩
      simp [Cond.eval, Opd.eval, hB.2.1, ] at hc; omega
    · refine ⟨fun st => ∃ n, AllocBase args n st ∧ 0 ≤ n ∧ n ≤ (st.reg 2).toInt ∧ st.reg 4 = .int 16 ∧
          st.reg 5 = .int 0, ?_, Or.inr ⟨by decide, fun _ _ _ => trivial⟩,
        Or.inr ⟨by decide, fun st ⟨⟨n, hB, h0, h1, h4, h5⟩, hc⟩ _ =>
          ⟨n, 16, 0, ⟨hB, h0, h1, ?_, Int.le_refl _, rfl, h4, h5⟩⟩⟩⟩
      · refine .cons (B := fun st => ∃ n, AllocBase args n st ∧ 0 ≤ n ∧ n ≤ (st.reg 2).toInt ∧
            st.reg 4 = .int 16)
          (.op fun st ⟨n, ⟨ha, h0, h1, h3⟩, hn, hr⟩ _ => ⟨.int 16, by simp [Opd.eval, Op.apply, wrap, M],
            n, ⟨ha, by simp [h0], by simp [h1], by simp [h3]⟩, hn, by simpa using hr, by simp⟩) ?_
        exact .cons (.op fun st ⟨n, ⟨ha, h0, h1, h3⟩, hn, hr, h4⟩ _ => ⟨.int 0,
          by simp [Opd.eval, Op.apply, wrap, M], n, ⟨ha, by simp [h0], by simp [h1], by simp [h3]⟩, hn,
          by simpa using hr, by simp [h4], by simp⟩) .nil
      · have := of_decide_eq_false hc; simp only [Opd.eval, Val.toInt_int] at this; omega
    · refine ⟨_, .nil, Or.inr ⟨by decide, fun st ⟨⟨n, j, k, hL⟩, hc⟩ _ => ⟨n, j, k, hL, ?_⟩⟩,
        Or.inr ⟨by decide, fun st ⟨⟨n, j, k, hB, h0, h1, h2, h3, h4, h5, h6⟩, hc⟩ _ =>
          ⟨n, j, k, hB, h0, by omega, h3, h4, h5, h6⟩⟩⟩
      · simpa [Cond.eval, Opd.eval, hL.2.2.2.2.2.2.1] using hc
    · refine ⟨fun st => ∃ n j k, AllocLoop args st n (j - 1) (k + 1), ?_,
        Or.inr ⟨by decide, fun st h _ => by obtain ⟨n, j, k, h⟩ := h; exact ⟨n, j - 1, k + 1, h⟩⟩⟩
      refine .cons (B := fun st => ∃ n j k, AllocBase args n st ∧ 0 ≤ n ∧ n ≤ (st.reg 2).toInt ∧
          (st.reg 2).toInt < j ∧ j ≤ 16 ∧ j + k = 16 ∧ st.reg 4 = .int (j - 1) ∧ st.reg 5 = .int k)
        (.op fun st ⟨n, j, k, ⟨⟨ha, h0, h1, h3⟩, hn, hr, _, hjN, hjk, h4, h5⟩, hlt⟩ _ => ⟨.int (j - 1), ?_,
          n, j, k, ⟨ha, by simp [h0], by simp [h1], by simp [h3]⟩, hn, by simpa using hr, by simpa using hlt,
            hjN, hjk, by simp, by simp [h5]⟩) ?_
      · simp only [Opd.eval, h4, Op.apply, Option.some.injEq, Val.int.injEq]
        exact wrap_small (by simp only [M]; omega) (by simp only [M]; omega)
      refine .cons (.op fun st ⟨n, j, k, ⟨ha, h0, h1, h3⟩, hn, hr, hlt, hjN, hjk, h4, h5⟩ _ =>
        ⟨.int (k + 1), ?_, n, j, k, ⟨ha, by simp [h0], by simp [h1], by simp [h3]⟩, hn, by simpa using hr,
          by simp; omega, by omega, by omega, by simp [h4], by simp⟩) .nil
      simp only [Opd.eval, h5, Op.apply, Option.some.injEq, Val.int.injEq]
      exact wrap_small (by simp only [M]; omega) (by simp only [M]; omega)
    · exact ⟨_, .nil, Or.inr ⟨by decide, fun _ _ _ => trivial⟩⟩
    · refine ⟨fun st => ∃ n x, args.getD 0 (.int 0) = .int n ∧ st.reg 7 = .ptr x x (x + n), ?_,
        Or.inr fun st ⟨n, x, ha, h7⟩ _ => ⟨x, n, ha, by simp [Opd.eval, h7]⟩⟩
      refine .cons (B := fun st => ∃ n j k, AllocBase args n st ∧ 0 ≤ n ∧ n ≤ j ∧ j ≤ 16 ∧ j + k = 16 ∧
          st.reg 4 = .int j ∧ st.reg 6 = .ptr (1 + k) 1 17)
        (.op fun st ⟨n, j, k, ⟨ha, h0, h1, h3⟩, hn, hnj, hj, hjk, h4, h5⟩ _ => ⟨.ptr (1 + k) 1 17,
          by simp [Opd.eval, h3, h5, Op.apply], n, j, k, ⟨ha, by simp [h0], by simp [h1], by simp [h3]⟩, hn, hnj,
          hj, hjk, by simp [h4], by simp⟩) ?_
      refine .cons (B := fun st => ∃ n j, AllocBase args n st ∧ 0 ≤ n ∧ n ≤ j ∧ j ≤ 16 ∧
          st.reg 4 = .int j ∧ ∃ x, st.reg 7 = .ptr x x (x + n))
        (.narrow fun st ⟨n, j, k, ⟨ha, h0, h1, h3⟩, hn, hnj, hj, hjk, h4, h6⟩ _ => .inl ⟨1 + k, 1, 17, n, h6,
          by simp [Opd.eval, h0], hn, by omega, by omega, n, j, ⟨ha, by simp [h0], by simp [h1], by simp [h3]⟩, hn,
          hnj, hj, by simp [h4], 1 + k, by simp⟩) ?_
      refine .cons (B := fun st => ∃ n, AllocBase args n st ∧ ∃ x, st.reg 7 = .ptr x x (x + n))
        (.op fun st ⟨n, j, ⟨ha, h0, h1, h3⟩, hn, hnj, hj, h4, x, h7⟩ _ => ⟨.int (wrap (j - n)),
          by simp [Opd.eval, h0, h4, Op.apply], n, ⟨ha, by simp [h0], by simp [h1], by simp [h3]⟩, x,
          by simp [h7]⟩) ?_
      exact .cons (.store fun st ⟨n, ⟨ha, _, h1, _⟩, x, h7⟩ _ => ⟨0, by simp [St.access, h1], n, x, ha,
        by simp [St.store, h7]⟩) .nil

theorem client_ok : FnOk Rules.full allocProg client escNone (allocPred 0) := by
  refine ⟨escNone_closed fun blk hb i hi r s => ?_, by decide, fun _ _ _ => trivial, fun args b blk hb => ?_⟩
  · simp [client] at hb; subst hb; simp at hi; rcases hi with rfl | rfl | rfl <;> simp
  · rcases b with _ | b <;> simp [client] at hb; subst hb
    refine ⟨fun _ => True, ?_, Or.inr fun _ _ _ => trivial⟩
    refine .cons (B := fun st => ∃ x, st.reg 0 = .ptr x x (x + 4))
      (.call (fun _ _ _ _ => ⟨4, rfl⟩) fun st m t v _ _ hv _ => ?_) ?_
    · obtain ⟨x, n, hn, rfl⟩ := hv
      simp [Opd.eval] at hn; subst hn
      exact ⟨x, by simp⟩
    refine .cons (B := fun st => ∃ x, st.reg 1 = .ptr (x + 2) x (x + 4))
      (.op fun st ⟨x, h0⟩ _ => ⟨.ptr (x + 2) x (x + 4), by simp [Opd.eval, h0, Op.apply], x, by simp⟩) ?_
    exact .cons (.load fun st ⟨x, h1⟩ _ => ⟨x + 2, by simp [St.access, h1]; omega, trivial⟩) .nil

theorem allocProg_checked : Checked Rules.full allocProg (fun _ => escNone) allocPred := by
  intro f fn hf
  rcases f with _ | f <;> simp only [allocProg, twoFn] at hf <;> simp at hf <;> subst hf
  · exact client_ok
  · exact alloc_ok f

/-- The client, started with memory that holds pointers only into the globals, reaches no UB and no failed
`check`: `bounds_sound` applied to the accepted program. -/
theorem client_safe (ω : Nat → Int) (n : Nat) (st : St) (hclean : InitClean allocProg st.mem []) :
    (run allocProg ω n client 0 (st.entry [])).Safe (client.post []) :=
  bounds_sound allocProg_checked allocProg_premises.1 allocProg_premises.2.1 allocProg_premises.2.2 ω n 0 client
    rfl [] st trivial hclean

def roomFull : St := ⟨fun _ => .int 0, updI (fun _ => .int 0) 0 (.int 16), 0⟩

/-- With `room = N` at the start, the client returns. -/
theorem client_runs :
    (match run allocProg ω0 20 client 0 (roomFull.entry []) with | .ret _ _ => true | _ => false) = true := by
  decide +kernel

end SafeC.BoundsCore
