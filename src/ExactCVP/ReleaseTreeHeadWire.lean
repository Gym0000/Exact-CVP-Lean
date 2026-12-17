import ExactCVP.ReleaseTreeHeadInput

/-! # Paying for the two copies and proving the physical handoff -/

namespace CVPRelease.TreeHead

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)

open Transfers (bounded loaded touched)

variable {d r D c : ℕ} {a : Args} {q : Request d r D c} {M : Maps (15*d) r}
    {m u v : Memory} {P : Program} {s t z : State}

def saveWidth (a : Args) (d r : ℕ) :=
  d.size + r.size + a.j.size + a.cap.size + a.used.size + a.concat.size + a.remaining.size

def wireWidth (a : Args) (q : Request d r D c) :=
  a.p.size + 3*(15*d+r).size + 4 + a.k.size + q.xs.length.size + q.nOrig.size +
    c.size + (LeafPorts.stride q).size

theorem Header.bounded (h : Header a d r m) : bounded save (saveWidth a d r) m := by
  simp [Transfers.bounded,save,Transfers.src,Transfers.read,h.draw.dim,h.draw.cols,h.draw.level,
    h.cap,h.used,h.concat,h.remaining,LinftySVP.Algorithm.addressBits,FasterSVP.RAM.bitsN,Args.draw,saveWidth]
  omega

theorem Header.saved (h : Header a d r m) (l : loaded save m u) : Saved a d r u := by
  simp [loaded,save,Transfers.src,Transfers.dest,Transfers.read,h.draw.dim,h.draw.cols,
    h.draw.level,h.cap,h.used,h.concat,h.remaining,Args.draw] at l
  exact ⟨l.1,l.2.1,l.2.2.1,l.2.2.2.1,l.2.2.2.2.1,l.2.2.2.2.2.1,l.2.2.2.2.2.2⟩

theorem Header.input (h : Header a d r m) (fr : SameOutside (touched save) m u) :
    MatrixDraw.Input (a.draw d r) u :=
  ⟨(fr _ (by rw [mem_save]; decide)).trans h.draw.dim,
    (fr _ (by rw [mem_save]; decide)).trans h.draw.cols,
    (fr _ (by rw [mem_save]; decide)).trans h.draw.level,
    (fr _ (by rw [mem_save]; decide)).trans h.draw.free⟩

theorem wire_bounded (b : Fit a q) (h : Durable a q m) (k : m 103 = a.k)
    (p : MatrixDraw.Pointers (a.draw d r) m) : bounded wire (wireWidth a q) m := by
  have addr (i : ℕ) (hi : i ≤ a.p) : i.size ≤ a.p.size := Nat.size_le_size hi
  have hs := addr a.sums ((Nat.le_add_right ..).trans b.sums)
  have ht := addr a.table ((Nat.le_add_right ..).trans b.records)
  have hr := addr a.rows b.rows
  have hq := addr a.qs ((Nat.le_add_right ..).trans b.pairs)
  have hn : (a.draw d r).next.size ≤ a.p.size + 2*(15*d+r).size + 4 :=
    MatrixDraw.next_bits _
  have hx : (a.draw d r).raw.size ≤ (a.draw d r).next.size :=
    Nat.size_le_size (Nat.le_add_right ..)
  have hy : (a.draw d r).square.size ≤ (a.draw d r).raw.size :=
    Nat.size_le_size ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  simp [bounded,wire,Transfers.src,Transfers.read,k,h.children,h.sums,h.table,h.rank,h.orig,
    h.rows,h.cut,h.pairs,h.stride,p.matrix,p.free,p.shear,LinftySVP.Algorithm.addressBits,FasterSVP.RAM.bitsN,wireWidth]
  have : bits (15*(d : ℤ) + r) = (15*d+r).size := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using Setup.bits_nat (15*d+r)
  omega

theorem wire_loaded (h : Durable a q m) (k : m 103 = a.k)
    (p : MatrixDraw.Pointers (a.draw d r) m) (l : loaded wire m u) :
    u 163 = ((a.draw d r).raw : ℤ) ∧
      (LeafPorts.params (keyed q M) (a.bases d r) a.k).Regs u := by
  simp [loaded,wire,Transfers.src,Transfers.dest,Transfers.read,k,h.children,h.sums,h.table,
    h.rank,h.orig,h.rows,h.cut,h.pairs,h.stride,p.matrix,p.free,p.shear] at l
  obtain ⟨raw,N,sums,table,n,orig,free,rows,mat,count,cut,qs,stride⟩ := l
  exact ⟨raw,N,sums,table,n,orig,free,rows,mat,count,cut,qs,stride⟩

/-- Everything needed for later routing survives the ports call. -/
structure Kept (a : Args) (q : Request d r D c) (M : Maps (15*d) r) (m u : Memory) : Prop where
  saved : Saved a d r u
  rawPtr : u 163 = ((a.draw d r).raw : ℤ)
  resident : MatrixDraw.Resident (a.draw d r) M u
  regs : Durable a q u
  persistent : ∀ i, 150 ≤ i → i ≤ 159 → u i = m i
  marks : u 103 = a.k
  earlier : Earlier a m u

theorem Kept.keep (h : Kept a q M m u) (high : 265 ≤ a.p)
    (same : ∀ i, 103 ≤ i → i ≤ 167 → v i = u i)
    (heap : ∀ i, 256 < i → i < (a.draw d r).next → v i = u i) : Kept a q M m v := by
  have p : (a.draw d r).p = a.p := rfl
  have grow : a.p ≤ (a.draw d r).next := by rw [MatrixDraw.Params.next_eq,p]; omega
  exact ⟨h.saved.keep (fun i lo hi _ => same i (by omega) hi),
    (same _ (by decide) (by decide)).trans h.rawPtr,
    h.resident.frame (fun i hi => same i (by omega) (by omega))
      (fun i lo hi => heap i (by omega) hi),
    h.regs.keep (fun i lo hi => same i (by omega) (by omega)),
    fun i lo hi => (same i (by omega) (by omega)).trans (h.persistent i lo hi),
    (same _ le_rfl (by decide)).trans h.marks,
    fun i lo hi => (heap i lo (hi.trans_le grow)).trans (h.earlier i lo hi)⟩

/-- The wire sources all refer to the actual state after the draw. -/
structure DrawExit (a : Args) (q : Request d r D c) (M : Maps (15*d) r)
    (m u : Memory) : Prop where
  saved : Saved a d r u
  resident : MatrixDraw.Resident (a.draw d r) M u
  regs : Durable a q u
  persistent : ∀ i, 150 ≤ i → i ≤ 159 → u i = m i
  marks : u 103 = a.k
  earlier : Earlier a m u

theorem Entry.afterDraw (h : Entry a q m) (load : loaded save m v)
    (first : SameOutside (touched save) m v)
    (fr : SameOutside (MatrixDraw.writes (a.draw d r)) v u)
    (resident : MatrixDraw.Resident (a.draw d r) M u) : DrawExit a q M m u := by
  have high : 265 ≤ (a.draw d r).p := h.fit.high
  have keep (i : ℕ) (lo : 150 ≤ i) (hi : i ≤ 159) : u i = m i :=
    (fr _ (by rw [MatrixDraw.mem_writes]; omega)).trans (first _ (by rw [mem_save]; omega))
  refine ⟨(h.header.saved load).keep (fun i lo hi _ => fr _ (by rw [MatrixDraw.mem_writes]; omega)),
    resident,h.regs.keep (fun i lo hi => keep i lo (by omega)),keep,?_,?_⟩
  · exact (fr _ (by rw [MatrixDraw.mem_writes]; omega)).trans
      ((first _ (by rw [mem_save]; decide)).trans h.header.count)
  · intro i lo hi
    have : i < (a.draw d r).p := hi
    exact (fr _ (by rw [MatrixDraw.mem_writes]; omega)).trans (first _ (by rw [mem_save]; omega))

theorem DrawExit.wired (h : DrawExit a q M m u) (high : 265 ≤ a.p)
    (fr : SameOutside (touched wire) u v) (l : loaded wire u v) :
    Kept a q M m v ∧ (LeafPorts.params (keyed q M) (a.bases d r) a.k).Regs v := by
  obtain ⟨raw,regs⟩ := wire_loaded (M := M) h.regs h.marks h.resident.pointers l
  have hp : 265 ≤ (a.draw d r).p := high
  exact ⟨⟨h.saved.keep (fun i lo hi ne => fr i (by rw [mem_wire]; omega)),raw,
    h.resident.frame (fun i hi => fr i (by rw [mem_wire]; omega))
      (fun i lo _ => fr i (by rw [mem_wire]; omega)),
    h.regs.keep (fun i lo hi => fr i (by rw [mem_wire]; omega)),
    fun i lo hi => (fr i (by rw [mem_wire]; omega)).trans (h.persistent i lo hi),
    (fr _ (by rw [mem_wire]; decide)).trans h.marks,
    fun i lo hi => (fr i (by rw [mem_wire]; omega)).trans (h.earlier i lo hi)⟩,regs⟩

#print axioms Header.bounded
#print axioms wire_bounded
#print axioms Entry.afterDraw
#print axioms DrawExit.wired
end CVPRelease.TreeHead
