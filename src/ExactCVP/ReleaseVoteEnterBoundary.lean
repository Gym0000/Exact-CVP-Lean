import ExactCVP.ReleaseVoteEnterEntry

/-!
# Boundary executions

The singleton fixture fills all other low cells and both output arrays
with an arbitrary integer, including the old source pointer in 228.
The reservation ends exactly at the first clean guest cell.
-/

namespace CVPRelease.VoteEnter

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace Boundary

def singleton : Block 1 := ⟨fun _ _ => 1, fun _ _ => 3, fun _ _ => 0⟩

/-- The last test on the fourth child of the top level. -/
def last : WalkState.State := WalkState.State.cursor 1 2 0 3 6 false none

theorem last_valid : last.Valid 2 := by
  constructor <;> simp [last, WalkState.State.cursor]

def word (c : WalkState.State) (r k : ℕ) (old : ℤ) (i : ℕ) : ℤ :=
  if i = 204 then 274 else if i = 210 then 1 else if i = 211 then 2 else
  if i = 212 then 258 else if i = 213 then 261 else if i = 214 then 32 else
  if i = 215 then r else if i = 218 then Vote.repetitions k else
  if i = 219 then 274 else if i = 220 then 873 else if i = 240 then 2 else
  if i = 241 then c.level else if i = 242 then c.scale else if i = 243 then c.goal else
  if i = 244 then WalkState.rhs 2 c.index else if i = 245 then c.old else
  if i = 246 then c.child else if i = 247 then c.index else
  if i = 248 then Verdict.word c.seen else if i = 249 then WalkState.bestWord c.best else
  if i = 255 then c.phase.code else if i = 258 then 1 else if i = 259 then 3 else
  if i = 260 then 0 else old

noncomputable def memory (c : WalkState.State) (r k : ℕ) (old : ℤ) : Memory :=
  Finsupp.onFinset (Finset.range 873) (fun i => if i < 873 then word c r k old i else 0)
    (by
      intro i hi
      by_contra hn
      exact hi (ite_eq_right (mt Finset.mem_range.mpr hn)))

noncomputable def caller (c : WalkState.State) (r k : ℕ) (old : ℤ) : State :=
  { init (memory c r k old) with pc := 3 }

theorem relocate_well (m : Memory) (pc : ℕ) : WellFormed {init m with pc := pc} :=
  init_wellFormed m

variable {c : WalkState.State} {r : ℕ}

theorem fixture (valid : c.Valid 2) (ask : c.phase = .ask) (hr : r < 32768)
    (k : ℕ) (old : ℤ) :
    Pending (by decide) singleton 2 258 261 2 r c 274 873 k (caller c r k old).mem := by
  have enc : BlockABI.Encoded (caller c r k old).mem 258 singleton := by
    refine ⟨?_, ?_, ?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl
  have data : Fits singleton 2 := by intro _ _; simp [singleton]
  have high : Guest.Clean 873 (caller c r k old).mem := by
    intro i hi
    change (if i < 873 then word c r k old i else 0) = 0
    exact ite_eq_right (Nat.not_lt.mpr hi)
  exact ⟨⟨enc, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl, rfl, rfl, rfl, high⟩, ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩,
    le_rfl, by decide, data, hr, valid, ask,
    WalkState.State.query_valid valid (by decide) singleton le_rfl r⟩

def highQuery := last.query (by decide) singleton 2 2 32767

def highFields : List ℤ :=
  [2, -2048,-2048,-2048,-2048, 1023,1023,1023,1023, 0,0,0,0]

theorem high_fields : HashBlock.fields highQuery = highFields := by decide

theorem high_wire : Signed.wire highQuery = CVPBase.Encoding.encode highFields :=
  congrArg CVPBase.Encoding.encode high_fields

theorem high_length : (Signed.wire highQuery).length = 206 := by
  rw [high_wire, OutStream.payload_length]
  decide

theorem high_cost : cost highQuery = 1906 := by
  have eq := cost_eq highQuery
  rw [high_length] at eq
  omega

/-- The maximum multiplier, with dirty hash scratch, encoder scratch,
control, vote scratch, fields, header and final reserved cell. -/
theorem dirty (k : ℕ) (old : ℤ) :
    let m := (caller last 32767 k old).mem
    m 30 = old ∧ m 205 = old ∧ m 228 = old ∧ m 256 = old ∧ m 261 = old ∧
      m 274 = old ∧ m 872 = old ∧ m 873 = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def host (Z after : Program) : Program := [.halt,.halt,.halt] ++ linked 3 Z ++ after

theorem host_placed (Z after : Program) : Guest.Placed (host Z after) 3 (linked 3 Z) :=
  linked_placed [.halt,.halt,.halt] Z after

/-- A nonzero entry PC and the actual following instruction of the vote.
All tags are checked against an explicit signed field list. The old word
at 228 can even be negative or much wider than the operand allowance. -/
theorem dirty_max (k : ℕ) (old : ℤ) (Z after : Program) :
    let s := caller last 32767 k old
    let H := host Z after
    ∃ t : State, run H 1906 s = PMF.pure t ∧ t.pc = 122 ∧ t.halted = false ∧
      H[t.pc]? = some (.const 216 0) ∧ t.mem 216 = old ∧ t.mem 228 = old ∧
      WordsAt t.mem 261 highFields ∧ t.mem 274 = 206 ∧
      Pilot.B.Tagged t.mem 275 (CVPBase.Encoding.encode highFields) ∧
      t.mem 201 = 481 ∧ t.mem 481 = old ∧ t.mem 872 = old ∧
      Repeat.Start 873 274 (Vote.repetitions k) t (Signed.wire highQuery) ∧
      ∀ i ≤ 1906, ∀ z ∈ (run H i s).support,
        z.mem 204 = 274 ∧ z.mem 228 = old ∧ z.mem 481 = old ∧ Guest.Clean 873 z.mem := by
  intro s H
  have b := fixture last_valid rfl (r := 32767) (by decide) k old
  obtain ⟨here, next⟩ := parts (host_placed Z after)
  obtain ⟨t, path⟩ := placed_exact (s := s) (H := H) (W := window 2 2 274) b le_rfl le_rfl rfl
    (relocate_well (memory last 32767 k old) 3) here
  obtain ⟨span, ret⟩ := path 122 le_rfl
  have pc : t.pc = 122 := ret.pc
  have fetch : H[t.pc]? = some (.const 216 0) := by
    rw [pc]
    exact next 0 (by rw [Repeat.size]; omega)
  have msg : Serialized 261 274 873 highQuery t.mem := ret.done.toSerialized
  have data : WordsAt t.mem 261 (HashBlock.fields highQuery) := msg.fields.data
  have tags : Pilot.B.Tagged t.mem 275 (Signed.wire highQuery) := msg.tags
  have head := msg.header
  have endPtr := msg.endPtr
  rw [high_length] at head endPtr
  rw [high_fields] at data
  rw [high_wire] at tags
  have reg := ret.done.saved.registers
  have len := high_length
  unfold highQuery at len
  have keep := ret.done.slack
  rw [len] at keep
  rw [← high_cost]
  refine ⟨t, span.run, pc, ret.start.live, fetch, reg 216 (by decide) (by decide),
    reg 228 (by decide) (by decide), data, head, tags, endPtr, keep 481 le_rfl,
    keep 872 (by decide), ret.start, ?_⟩
  intro i hi z hz
  obtain ⟨res, saved, slack⟩ := ret.kept_at b hi hz
  rw [len] at slack
  exact ⟨res.dest, saved.registers 228 (by decide) (by decide), slack 481 le_rfl, res.clean⟩

/-- Direct reads of the first sign, first negative sign and final tag. -/
theorem signs {m : Memory} (tags : Pilot.B.Tagged m 275 (CVPBase.Encoding.encode highFields)) :
    m 280 = 1 ∧ m 306 = 2 ∧ m 480 = 1 := by
  have len : (CVPBase.Encoding.encode highFields).length = 206 := high_wire ▸ high_length
  exact ⟨tags ⟨5, by omega⟩, tags ⟨31, by omega⟩, tags ⟨205, by omega⟩⟩

def first := WalkState.State.initial 2
def zeroQuery := first.query (by decide) singleton 2 2 0

theorem zero_wire : Signed.wire zeroQuery =
    [true,true,false,true,false,false] ++ List.replicate 24 false := by decide

theorem zero_cost : cost zeroQuery = 586 := by
  have eq := cost_eq zeroQuery
  rw [zero_wire, List.length_append, List.length_replicate] at eq
  simp only [List.length_cons, List.length_nil] at eq
  omega

/-- First test, multiplier zero and precision zero. In particular the
count is sixteen and the first unused tag cell retains its old value. -/
theorem zero_first (old : ℤ) :
    let m := (caller first 0 0 old).mem
    let W : Window := ⟨997, 873, 298, by decide⟩
    Runs W enter m 586 (allowance 261 274 2) (fun u =>
      u 218 = 16 ∧ u 228 = old ∧ u 274 = 30 ∧ u 275 = 2 ∧ u 276 = 2 ∧ u 277 = 1 ∧
      u 304 = 1 ∧ u 305 = old ∧ u 201 = 305 ∧ Guest.Clean 873 u ∧
      Pilot.B.Tagged u 275 ([true,true,false,true,false,false] ++ List.replicate 24 false)) := by
  intro m W
  have b := fixture (c := first) (WalkState.State.valid_initial 2) rfl (r := 0) (by decide) 0 old
  obtain ⟨u, path, done⟩ := enter_exact (W := W) b le_rfl le_rfl
  have msg : Serialized 261 274 873 zeroQuery u := done.toSerialized
  have tags := msg.tags
  have len : (Signed.wire zeroQuery).length = 30 := by rw [zero_wire]; rfl
  have head := msg.header
  have ptr := msg.endPtr
  rw [len] at head ptr
  rw [zero_wire] at tags
  have tail := done.slack
  unfold zeroQuery at len
  rw [len] at tail
  rw [← zero_cost]
  apply (path.enlarge (writes_allowed b.legal)).runs
  exact ⟨done.rounds, done.saved.registers 228 (by decide) (by decide), head,
    tags ⟨0, by decide⟩, tags ⟨1, by decide⟩, tags ⟨2, by decide⟩, tags ⟨29, by decide⟩,
    tail 305 le_rfl, ptr, done.clean, tags⟩

def bottom := WalkState.State.start 0 1 0
def squareQuery := bottom.query (by decide) HashBlock.Boundary.asymmetric 2 4 128
def squareFields : List ℤ := [2, 0,1,2,3, 4,5,6,7, 8,10,9,11]

theorem square_fields : HashBlock.fields squareQuery = squareFields := by decide

theorem square_length : (Signed.wire squareQuery).length = 96 := by
  have eq : Signed.wire squareQuery = CVPBase.Encoding.encode squareFields :=
    congrArg CVPBase.Encoding.encode square_fields
  rw [eq, OutStream.payload_length]
  decide

/-- With no padding, all twelve distinct source words can be observed.
The wire contains AC in row-major order even though the input stores CA. -/
theorem equal_sides {m : Memory} {k : ℕ}
    (res : Resident HashBlock.Boundary.asymmetric 2 258 270 4 128 bottom 283 882
      (Vote.repetitions k) m) :
    Runs (window 4 2 283) enter m 1081 (allowance 270 283 2) (fun u =>
      BlockABI.Encoded u 258 HashBlock.Boundary.asymmetric ∧ WordsAt u 270 squareFields ∧
      u 283 = 96 ∧ Pilot.B.Tagged u 284 (CVPBase.Encoding.encode squareFields) ∧
      u 380 = m 380 ∧ Guest.Clean 882 u) := by
  have valid : bottom.Valid 4 :=
    WalkState.State.valid_start (by decide) rfl (by decide)
  have b : Pending (by decide) HashBlock.Boundary.asymmetric 2 258 270 4 128 bottom 283 882 k m :=
    ⟨res, ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, le_rfl, le_rfl,
      HashBlock.Boundary.asymmetric_widths.entries, by decide, valid, rfl,
      WalkState.State.query_valid valid (by decide) _ le_rfl 128⟩
  have costSq : cost squareQuery = 1081 := by
    have eq := cost_eq squareQuery
    rw [square_length] at eq
    omega
  obtain ⟨u, path, done⟩ := enter_exact (W := window 4 2 283) b le_rfl le_rfl
  have msg : Serialized 270 283 882 squareQuery u := done.toSerialized
  have data : WordsAt u 270 (HashBlock.fields squareQuery) := msg.fields.data
  have tags := msg.tags
  have head := msg.header
  have eq : Signed.wire squareQuery = CVPBase.Encoding.encode squareFields :=
    congrArg CVPBase.Encoding.encode square_fields
  rw [square_fields] at data
  rw [square_length] at head
  rw [eq] at tags
  have tail := done.slack
  have len := square_length
  unfold squareQuery at len
  rw [len] at tail
  rw [← costSq]
  exact (path.enlarge (writes_allowed b.legal)).runs
    ⟨done.encoded, data, head, tags, tail 380 le_rfl, done.clean⟩

end Boundary
end CVPRelease.VoteEnter
