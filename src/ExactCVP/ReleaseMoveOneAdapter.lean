import ExactCVP.ReleaseMoveOneLayout

/-! # A fixed charged adapter between the movement planner and the issued dispatch -/

namespace CVPRelease.MoveOne

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open MoveInit (q)

/-- Reconstruct the matrix base from the end of the residue vector.
Register 246 saves the height for reuse. The last four operations compute the wire base as r + 2 * (m*n + 1). -/
def ops : Ops :=
  [.const r[20] 1, .add r[226] r[225] r[210],
   .mul r[230] r[100] r[20], .mul r[231] r[210] r[20],
   .mul r[232] r[101] r[20], .mul r[233] r[226] r[20],
   .add r[234] r[228] r[100], .mul r[235] r[102] r[20],
   .mul r[240] r[100] r[20], .mul r[241] r[101] r[20],
   .mul r[242] r[228] r[20], .mul r[243] r[102] r[20],
   .mul r[244] r[103] r[20], .mul r[245] r[104] r[20],
   .mul r[246] r[211] r[20],
   .mul r[21] r[100] r[210], .add r[21] r[21] r[20],
   .add r[21] r[21] r[21], .add r[204] r[234] r[21]]

def adapter : Text := block ops
def program (pc : ℕ) := fragment ctl (lowered adapter) pc
def writes : Finset ℕ := {20,21,204,226,230,231,232,233,234,235,240,241,242,243,244,245,246}
def window (P m n h u : ℕ) (e : ℤ) := DenomRAM.window (p P m n h) (bits e + u.size)
def fee (P m n h u : ℕ) (e : ℤ) (pc : ℕ) :=
  QueryRAM.charge (p P m n h) (pc+19) (bits e + u.size) 19

theorem size : (lowered adapter).size = 19 := rfl
theorem deterministic : coinFree (lowered adapter) = true := rfl
theorem program_length (pc : ℕ) : (program pc).length = 19 := by
  rw [program,fragment_length,size]

theorem mem_writes {i : ℕ} : i ∈ writes ↔ i = 20 ∨ i = 21 ∨ i = 204 ∨ i = 226 ∨
    230 ≤ i ∧ i ≤ 235 ∨ 240 ≤ i ∧ i ≤ 246 := by
  simp only [writes,Finset.mem_insert,Finset.mem_singleton]
  omega

variable {P b o m n h u : ℕ} {a t : Memory} {e : ℤ} {W : Window}
  {H : Program} {s v : State}

structure Ports (P m n b o h u : ℕ) (e : ℤ) (t : Memory) : Prop where
  args : QueryRAM.Args b (q P n h) (r P m n h) m n e t
  reserved : IssuedClip.Reserved m b (z P n h) u o e t
  bank : t 204 = (p P m n h : ℤ)
  matrix : t 226 = (q P n h : ℤ)
  height : t 246 = (h : ℤ)

theorem sizes (m n : ℕ) :
    QueryRAM.count m n = (m*n+1) + (m*n+1) := by
  unfold QueryRAM.count
  omega

theorem safe (d : Arena P b o m n) (saved : MoveInit.Saved P n h a)
    (entry : Caller m b u o e a) (hi : p P m n h ≤ W.hi) (wide : bits e + u.size ≤ W.width) :
    safeBlock W ops a := by
  have := d.sourceEnd
  have := d.outputEnd
  have := d.high
  have hp := hi
  unfold p r z MoveInit.next q MoveInit.r QueryRAM.count at hp
  have := MoveInit.length_formula n h
  have wh := address_word (w := W) (i := h) (by omega)
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wm := address_word (w := W) (i := m) (by omega)
  have wn := address_word (w := W) (i := n) (by omega)
  have wb := address_word (w := W) (i := b) (by omega)
  have wo := address_word (w := W) (i := o) (by omega)
  have wr := address_word (w := W) (i := MoveInit.r P n h) (by unfold MoveInit.r; omega)
  have wq := address_word (w := W) (i := MoveInit.r P n h+n) (by unfold MoveInit.r; omega)
  have wz := address_word (w := W) (i := MoveInit.next P n h)
    (by unfold MoveInit.next q MoveInit.r; omega)
  have wf := address_word (w := W) (i := MoveInit.next P n h+m)
    (by unfold MoveInit.next q MoveInit.r; omega)
  have w₁ := address_word (w := W) (i := m*n) (by omega)
  have w₂ := address_word (w := W) (i := m*n+1) (by omega)
  have w₃ := address_word (w := W) (i := m*n+1+(m*n+1)) (by omega)
  have wp := address_word hi
  rw [p, r, z, sizes] at wp
  have we := data_word (w := W) (show bits e ≤ W.width by omega)
  have wu := data_word (w := W) (show bits (u : ℤ) ≤ W.width by change u.size ≤ _; omega)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at wq wf w₁ w₂ w₃ wp
  simp at wm wn wb wo wr wz wu wh
  simp [ops, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
    Finsupp.update_apply, saved.res, saved.frontier, saved.rank, saved.height, wh, entry.rows, entry.source,
    entry.scale, entry.exponent, entry.output, one, wm, wn, wb, wo, wr, wq, wz, wf,
    w₁, w₂, w₃, we, wu]
  omega

theorem exactRun (d : Arena P b o m n) (saved : MoveInit.Saved P n h a)
    (entry : Caller m b u o e a) :
    ∃ t, Edge.ExactRun (window P m n h u e) adapter a t 19 writes ∧ Ports P m n b o h u e t := by
  have wr : writesIn writes ops a := by
    simp [writesIn,writes,ops,lower,writeAddress]
  have ok := safe (W := window P m n h u e) d saved entry le_rfl le_rfl
  refine ⟨_,Edge.ExactRun.ofBlock _ ok wr,⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp [ops,evalBlock,lower,eval,Finsupp.update_apply,saved.res,saved.rank,saved.height,
    saved.frontier,entry.rows,entry.source,entry.output,entry.exponent,entry.scale,p,r,z,q,sizes]

theorem runs (d : Arena P b o m n) (saved : MoveInit.Saved P n h a)
    (entry : Caller m b u o e a) :
    Runs (window P m n h u e) adapter a 19 writes (Ports P m n b o h u e) ∧
    PrefixIn adapter a 19 writes := by
  obtain ⟨_,path,post⟩ := exactRun d saved entry
  exact ⟨path.runs post,path.writes⟩

/-- The placed block has one exact count and retains the actual instruction bill. -/
theorem placed (d : Arena P b o m n) (saved : MoveInit.Saved P n h s.mem)
    (entry : Caller m b u o e s.mem) (live : s.halted = false) (site : At H s.pc (program s.pc)) :
    ∃ v, QueryRAM.Returned (window P m n h u e) H s v adapter 19 19 writes ∧
      Ports P m n b o h u e v.mem ∧ v.pc = s.pc+19 ∧ v.time ≤ s.time + fee P m n h u e s.pc := by
  obtain ⟨t,path,post⟩ := exactRun d saved entry
  obtain ⟨v,eq,pc,_,span⟩ := path.steps s rfl
  subst t
  have law := (span H live site _ le_rfl).run
  have ret := IssuedClip.billed path deterministic live site law le_rfl
  refine ⟨v,ret,post,pc,?_⟩
  have tm := ret.time
  rw [pc,size] at tm
  exact tm

end CVPRelease.MoveOne
