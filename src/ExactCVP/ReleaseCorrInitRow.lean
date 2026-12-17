import ExactCVP.ReleaseCorrInitCode

/-! # A physical row transfer with a precise store footprint and read log -/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Program State Memory run bits space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun RowAt Observed Log)
open Correction (count)

open Chunks (indirect blockLog)

variable {W : Window} {copy : Bool} {src dst n j : ℕ} {x : Fin n → ℤ} {u v : Memory}

/-- The source of a copy may be in the register bank (for the descriptor)
or high memory. Zero mode has neither a load nor a source requirement. -/
structure Region (W : Window) (copy : Bool) (src dst n : ℕ) : Prop where
  high : 256 < dst
  endDst : dst+n ≤ W.hi
  endSrc : src+n ≤ W.hi
  protectedSrc : copy = true → ∀ i : Fin n, src+i.val ∉ rowWrites dst n

def Payload (copy : Bool) (src : ℕ) (x : Fin n → ℤ) (u : Memory) : Prop :=
  if copy then RowAt u src x else ∀ i, x i = 0

theorem Payload.keep (h : Payload copy src x u) (r : Region W copy src dst n)
    (fr : SameOutside (rowWrites dst n) u v) : Payload copy src x v := by
  cases copy
  · exact h
  · exact fun i => (fr _ (r.protectedSrc rfl i)).trans (h i)

structure Cursors (src dst j : ℕ) (u : Memory) : Prop where
  one : u 8 = 1
  left : u 9 = ↑j
  dest : u 10 = ↑dst
  fromAddr : u 11 = ↑src

def coordinate (copy : Bool) (src dst : ℕ) (x : Fin n → ℤ) (i : Fin n) : Log :=
  [none, none, if copy then some (.read (src+i.val) (x i)) else none, none,
    some (.write (dst+i.val) (x i))]

def rowLog (copy : Bool) (src dst : ℕ) (x : Fin n → ℤ) : Log :=
  Edge.loopLog (coordinate copy src dst x) n le_rfl

theorem rowLog_length (copy : Bool) (src dst : ℕ) (x : Fin n → ℤ) :
    (rowLog copy src dst x).length = rowTicks n :=
  Edge.loopLog_length (ticks := 5) (fun _ => rfl) _ _

/-- The only high store is at the decremented cursor. Even the old
destination word may have unbounded width. -/
theorem one_word (r : Region W copy src dst n) (i : Fin n)
    (cur : Cursors src dst (i.val+1) u) (data : Payload copy src x u)
    (fit : bits (x i) ≤ (W.env 0).width) :
    (∃ v, ExactRun W (block (rowOps copy)) u v 5 (scratch ∪ {dst+i.val}) ∧
      Cursors src dst i.val v ∧ v (dst+i.val) = x i) ∧
    Observed (block (rowOps copy)) u (coordinate copy src dst x i) := by
  have lo := r.high
  have hi := r.endDst
  have hs := r.endSrc
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wi : bits (i.val : ℤ) ≤ (W.env 0).width := address_word (by omega)
  have wj : bits ((i.val : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have ws : bits (src : ℤ) ≤ (W.env 0).width := address_word (by omega)
  have wd : bits (dst : ℤ) ≤ (W.env 0).width := address_word (by omega)
  have sa : bits ((src : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have da : bits ((dst : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have es : ((src : ℤ) + i.val).toNat = src+i.val := by omega
  have ed : ((dst : ℤ) + i.val).toNat = dst+i.val := by omega
  have read : (if copy then (u.update 9 ↑i.val |>.update 12 (↑src + ↑i.val)) (src+i.val)
      else 0) = x i := by
    cases copy
    · exact (data i).symm
    · have keep := r.protectedSrc rfl i
      rw [mem_rowWrites] at keep
      simp [Finsupp.update_apply, show src+i.val ≠ 9 by omega,
        show src+i.val ≠ 12 by omega, show u (src+i.val) = x i from data i]
  have safe : safeBlock W (rowOps copy) u := by
    cases copy <;> simp [rowOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
      Op.instruction, Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      cur.one, cur.left, cur.dest, cur.fromAddr, es, ed] at read wi ws wd ⊢
    all_goals rw [read]
    all_goals omega
  have writes : writesIn (scratch ∪ {dst+i.val}) (rowOps copy) u := by
    cases copy <;> simp [rowOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower,
      Op.writeAddress, Op.eval, Finsupp.update_apply, cur.one, cur.left, cur.dest, ed, mem_scratch]
  constructor
  · refine ⟨_, ExactRun.ofBlock _ safe writes, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals
      cases copy <;> simp (disch := omega) [rowOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower,
        Op.eval, Finsupp.update_apply, cur.one, cur.left, cur.dest, cur.fromAddr, es, ed] at read ⊢
    all_goals first | exact read | omega
  · apply Observed.ops _ (by cases copy <;> simp [rowOps, LinftySVP.Algorithm.Structured.Named.Op.lower])
    cases copy <;> simp [rowOps, coordinate, blockLog, indirect, LinftySVP.Algorithm.Structured.Named.Op.lower,
      Op.instruction, Op.eval, Finsupp.update_apply, cur.one, cur.left, cur.dest,
      cur.fromAddr, es, ed] at read ⊢
    all_goals simp [read]

/-- Destination coordinates at and above the countdown are complete. -/
structure Filling (copy : Bool) (src dst : ℕ) (x : Fin n → ℤ) (j : ℕ) (u : Memory) : Prop where
  cur : Cursors src dst j u
  data : Payload copy src x u
  done : ∀ i : Fin n, j ≤ i.val → u (dst+i.val) = x i

theorem Filling.control (h : Filling copy src dst x j u) (r : Region W copy src dst n) :
    Filling copy src dst x j (u.update ctl 1) := by
  have ctrl : ctl ∈ rowWrites dst n := mem_rowWrites.mpr (.inl (.inr rfl))
  have lo := r.high
  have eq : ctl = 256 := rfl
  refine ⟨?_, h.data.keep r ((SameOutside.refl _ u).update ctrl 1), fun i hi => ?_⟩
  · constructor <;> simp [eq, Finsupp.update_apply, h.cur.one, h.cur.left, h.cur.dest,
      h.cur.fromAddr]
  · simp [eq, Finsupp.update_apply, show dst+i.val ≠ 256 by omega, h.done i hi]

theorem Filling.step (h : Filling copy src dst x (j+1) u) (r : Region W copy src dst n)
    (fit : ∀ i, bits (x i) ≤ (W.env 0).width) (hj : j < n) :
    ∃ v, ExactRun W (block (rowOps copy)) u v 5 (rowWrites dst n) ∧
      Filling copy src dst x j v := by
  let i : Fin n := ⟨j, hj⟩
  obtain ⟨v, path, cursors, atJ⟩ := (one_word r i h.cur h.data (fit i)).1
  have lo := r.high
  have sub : scratch ∪ {dst+i.val} ⊆ rowWrites dst n := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton, mem_scratch, mem_rowWrites] at ha ⊢
    omega
  refine ⟨v, path.enlarge sub, cursors, h.data.keep r (path.frame.mono sub), ?_⟩
  intro l hl
  rcases hl.eq_or_lt with he | lt
  · have eq : l = i := Fin.ext he.symm
    exact eq.symm ▸ atJ
  · refine (path.frame _ ?_).trans (h.done l lt)
    simp only [Finset.mem_union, Finset.mem_singleton, mem_scratch, i]
    omega

theorem row_exact (r : Region W copy src dst n) (cur : Cursors src dst n u)
    (data : Payload copy src x u) (fit : ∀ i, bits (x i) ≤ (W.env 0).width) :
    (∃ v, ExactRun W (rowLoop copy) u v (rowTicks n) (rowWrites dst n) ∧ RowAt v dst x) ∧
    Observed (rowLoop copy) u (rowLog copy src dst x) := by
  have start : Filling copy src dst x n u := ⟨cur, data, fun i hi => by omega⟩
  have ctrl : ctl ∈ rowWrites dst n := mem_rowWrites.mpr (.inl (.inr rfl))
  have room : ctl < W.hi := r.high.trans_le ((Nat.le_add_right ..).trans r.endDst)
  have le : n ≤ W.hi := (Nat.le_add_left ..).trans r.endDst
  obtain ⟨v, path, post, _⟩ := ExactRun.countdown (r := 9) (b := block (rowOps copy))
    (I := Filling copy src dst x) (ticks := 5) room ctrl le (fun _ _ inv => inv.cur.left)
    (fun _ _ inv => inv.control r) (fun _ _ lt inv => inv.step r fit lt) start
  exact ⟨⟨v, path, fun i => post.done i (Nat.zero_le _)⟩,
    Observed.countdown (reg := 9) (I := Filling copy src dst x)
      (f := coordinate copy src dst x) (ticks := 5) (fun _ => rfl)
      (fun _ _ inv => inv.cur.left) (fun _ _ inv => inv.control r)
      (fun _ _ lt inv => inv.step r fit lt)
      (fun i _ inv => (one_word r i inv.cur inv.data (fit i)).2) start⟩

/-- A four-instruction prologue can supply the cursors without inspecting
any existing destination or control word. -/
theorem transfer_exact {ops : Ops} (r : Region W copy src dst n)
    (start : ExactRun W (block ops) u v 4 scratch) (cur : Cursors src dst n v)
    (direct : Observed (block ops) u [none, none, none, none])
    (data : Payload copy src x u) (fit : ∀ i, bits (x i) ≤ (W.env 0).width) :
    (∃ z, ExactRun W (.seq (block ops) (rowLoop copy)) u z (replaceTicks n)
      (rowWrites dst n) ∧ RowAt z dst x) ∧
    Observed (.seq (block ops) (rowLoop copy)) u
      ([none, none, none, none] ++ rowLog copy src dst x) := by
  have first := start.enlarge (show scratch ⊆ rowWrites dst n from Finset.subset_union_left)
  obtain ⟨⟨z, path, done⟩, log⟩ := row_exact r cur (data.keep r first.frame) fit
  exact ⟨⟨z, first.seq path, done⟩, direct.seq start rfl log⟩

#print axioms row_exact
#print axioms transfer_exact

end CVPRelease.CorrInit
