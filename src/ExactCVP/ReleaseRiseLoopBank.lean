import ExactCVP.ReleaseRiseLoopData

/-! # Invariants at the header and the exit of the installed body -/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (Program State Memory run bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib
open SpineLaw (Table Width terminal)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)

variable {m n unit j : ℕ} {x : Input m n} {P body : Program}
  {u v : Memory} {entry s z : State} {xs ys : Table}

def Prior (endAddr : ℕ) (u v : Memory) : Prop :=
  ∀ i, 257 ≤ i → i < endAddr → v i = u i

/-- The only size bound needed for the two jumps through 164.
A new value must have been paid for by the slot that produced it. -/
noncomputable def cursorBits (x : Input m n) (unit : ℕ) := max x.firstFree.size unit

structure Bank (x : Input m n) (entry : State) (unit : ℕ) (xs : Table) (v : Memory) : Prop where
  metadata : Metadata x v
  prior : Prior x.firstFree entry.mem v
  table : Flat xs v
  cursor : v 164 = (free v : ℤ)
  floor : x.firstFree ≤ free v
  clean : Guest.Clean (free v) v
  size : (free v).size ≤ cursorBits x unit

theorem Bank.positive (b : Bank x entry unit xs v) : 0 < free v :=
  lt_of_lt_of_le (by decide : 0 < 257) (b.table.high.trans
    ((Nat.le_add_right ..).trans b.table.fit))

theorem Bank.keep (b : Bank x entry unit xs u) (fr : SameOutside SpineRise.writes u v) :
    Bank x entry unit xs v := by
  have eq := SpineRise.preserved fr
  have hi (i : ℕ) (h : 257 ≤ i) := eq i (.inl h)
  have changeFree : free v = free u := by rw [free,free,eq 164 (by decide)]
  have changeBase : base v = base u := by rw [base,base,eq 167 (by decide)]
  refine ⟨b.metadata.keep (fun i p => eq i (by unfold Protected at p; omega)),
    fun i l r => (hi i l).trans (b.prior i l r), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_,by rw [changeBase]; exact b.table.high,
      (eq 168 (by decide)).trans b.table.count,?_,?_⟩
    · rw [changeBase,eq 167 (by decide),b.table.addr]
    · rw [changeBase,changeFree]; exact b.table.fit
    · rw [changeBase]
      exact SpineRise.keep_words b.table.high b.table.words fr
  · rw [changeFree,eq 164 (by decide),b.cursor]
  · rw [changeFree]; exact b.floor
  · rw [changeFree]
    intro i h
    exact (hi i (b.table.high.trans ((Nat.le_add_right ..).trans (b.table.fit.trans h)))).trans
      (b.clean i h)
  · rw [changeFree]; exact b.size

/-- A slot postcondition. Preservation is checked only on return. It places
no restrictions on the ten published fields or any other scratch register. -/
structure Returned (body : Program) (pc : ℕ) (s : State) (ys : Table) (z : State) : Prop where
  location : z.pc = back body pc
  live : z.halted = false
  ports : ∀ i, i = 205 ∨ i = 217 ∨ i = 218 → z.mem i = s.mem i
  metadata : ∀ i, Protected i → z.mem i = s.mem i
  prior : Prior (free s.mem) s.mem z.mem
  table : Flat ys z.mem
  cursor : z.mem 164 = (free z.mem : ℤ)
  advance : free s.mem ≤ free z.mem
  clean : Guest.Clean (free z.mem) z.mem

variable {pc k : ℕ}

theorem Returned.bank (r : Returned body pc s ys z) (b : Bank x entry unit xs s.mem)
    (path : z ∈ (run P k s).support) (time : z.time ≤ s.time + unit) :
    Bank x entry unit ys z.mem := by
  refine ⟨b.metadata.keep r.metadata, fun i l h =>
    (r.prior i l (h.trans_le b.floor)).trans (b.prior i l h),
    r.table, r.cursor, b.floor.trans r.advance,r.clean,?_⟩
  rcases (QueryRAM.run_word path 164).2 with eq | paid
  · rw [free,eq]
    exact b.size
  · rw [r.cursor] at paid
    have size : (free z.mem).size ≤ unit := Nat.le_of_add_le_add_left (paid.trans time)
    exact size.trans (le_max_right ..)

theorem Returned.ready (r : Returned body pc s ys z) (b : Bank x entry unit xs s.mem)
    (h : Start x entry) (rd : SpineRise.Ready x.d x.seed x.frames j s.mem) :
    SpineRise.Ready x.d x.seed x.frames j z.mem :=
  rd.restore r.ports (fun i l hi => r.prior i (h.high.trans l) (hi.trans_le b.floor))

/-- The next invocation consumes the record at chronological index j.
Both support and rectangularity are maintained. -/
structure Head (x : Input m n) (entry : State) (unit j : ℕ) (hj : j < x.frames.length)
    (xs : Table) (s : State) : Prop where
  location : s.pc = header entry.pc
  live : s.halted = false
  ready : SpineRise.Ready x.d x.seed x.frames (j+1) s.mem
  bank : Bank x entry unit xs s.mem
  width : Width x.frames[j].remaining xs
  member : xs ∈ (x.dist j).support

/-- Exact output of the four instructions, retained as a witness of the
first physical header even when there are no subsequent emissions. -/
structure Booted (x : Input m n) (P : Program) (entry s : State) : Prop where
  path : ScheduleRAM.Return P bootOps x.firstFree.size 4 bootWrites entry s
  cursor : s.mem 164 = (x.firstFree : ℤ)
  addr : s.mem 167 = (x.firstFree : ℤ)
  count : s.mem 168 = 1

theorem booted (h : Start x entry) (place : Sites P body entry.pc) :
    ∃ s, Booted x P entry s := by
  obtain ⟨s,r,_,_,_,_,f,a,c⟩ := boot_run (free:=x.firstFree) h.output.cursor h.live place.init
  exact ⟨s,r,f,a,c⟩

theorem Booted.head (b : Booted x P entry s) (h : Start x entry) (unit : ℕ)
    (hj : j < x.frames.length) (last : j+1 = x.frames.length) :
    Head x entry unit j hj terminal s := by
  have keep := b.path.frame
  have high (i : ℕ) (l : 257 ≤ i) : s.mem i = entry.mem i :=
    keep i (by simp only [bootWrites, Finset.mem_insert, Finset.mem_singleton]; omega)
  have rd : SpineRise.Ready x.d x.seed x.frames (j+1) entry.mem := by
    rw [last]; exact SpineRise.ready_of_output h.output
  have floor : 257 ≤ x.firstFree := h.high.trans (Nat.le_add_right ..)
  have f : free s.mem = x.firstFree := by rw [free,b.cursor,Int.toNat_natCast]
  have a : base s.mem = x.firstFree := by rw [base,b.addr,Int.toNat_natCast]
  refine ⟨b.path.next,b.path.live,rd.restore (fun i p => keep i (by
    simp only [bootWrites,Finset.mem_insert,Finset.mem_singleton]; omega))
    (fun i l _ => high i (h.high.trans l)),?_,?_,?_⟩
  · refine ⟨h.metadata.keep (fun i p => keep i (by
      unfold Protected at p; simp only [bootWrites,Finset.mem_insert,Finset.mem_singleton]; omega)),
      fun i l _ => high i l, ⟨?_,a.symm ▸ floor,b.count,?_,fun i => Fin.elim0 i⟩,?_,f.ge,?_,?_⟩
    · rw [a,b.addr]
    · rw [a,f]; exact le_rfl
    · rw [f,b.cursor]
    · rw [f]
      exact fun i l => (high i (floor.trans l)).trans (h.clean i l)
    · rw [f]; exact le_max_left ..
  · rw [h.last hj last]
    simp [Width,terminal]
  · rw [x.dist_last last, PMF.mem_support_pure_iff]

#print axioms Returned.bank
#print axioms Booted.head
end CVPRelease.RiseLoop
