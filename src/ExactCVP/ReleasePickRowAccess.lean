import ExactCVP.ReleasePickRowPath

/-! Direct consequences for actual loads, stores and effective addresses. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {n k p last N len : ℕ} {a : Bases} {m z : Memory} {W : Window}
    {P : Program} {s u : State} {x : Batch n k p last}

theorem Batch.read_addresses {n p last : ℕ} (x : Batch n k p last) (a : Bases) :
    (x.reads a).map Prod.fst =
      (a.sums+(x.xs.length-1)) ::
        ((List.range' a.src
          (PickTicket.used (Suffix.total x.tab) (Weights.blocks x.front) * Nat.clog 2 (Suffix.total x.tab)) ++
          (PickTicket.searchReads a.sums (Suffix.lookup x.tab) (Suffix.attempt x.tab x.front)).map Prod.fst) ++
        (List.range' (a.table + x.index.val*(n-k)) (n-k)).reverse) := by
  erw [Batch.reads_eq, List.map_append, PickTicket.reads_addresses, rowReads_addresses]
  rfl

/-- In terms of the original ABI words, the destination and selected source
agree coordinate by coordinate. The saved total equals the original last sum. -/
theorem Result.physical (h : Resident x a m) (out : Result x a z) :
    z 204 = m ((m 210).toNat + ((m 211).toNat - 1)) ∧
    z 253 = m 213 + m 212 * (Nat.clog 2 (z 204).toNat : ℤ) ∧
    ∀ j : Fin (n-k), z ((m 250).toNat + (m 251).toNat + j.val) =
      m ((m 217).toNat + (z 215).toNat * ((m 248).toNat - (m 251).toNat) + j.val) := by
  refine ⟨?_,?_,fun j => ?_⟩
  · rw [h.ptr,h.len,Int.toNat_natCast,Int.toNat_natCast,h.toTable.last x.pos]
    exact out.saved
  · rw [out.cursor,h.start,h.attempts,out.saved,Int.toNat_natCast,Nat.cast_add]
    exact congrArg ((a.src : ℤ) + ·) (Nat.cast_mul (p+2) (Nat.clog 2 (Suffix.total x.tab)))
  · simp only [h.vecPtr,h.cut,h.tablePtr,h.dim,out.index,Int.toNat_natCast]
    exact (CenterRAM.coord_fields.mp out.suffix j).trans
      (CenterRAM.coord_fields.mp (h.records x.index) j).symm

theorem record_mem (base : ℕ) (i : Fin N) (j : Fin len) :
    rowBase base len i + j.val ∈ rg base (N*len) := by
  obtain ⟨lo,hi⟩ := row_range base len i
  rw [mem_rg]
  omega

theorem record_index {base : ℕ} {i l : Fin N} (j : Fin len)
    (lo : rowBase base len l ≤ rowBase base len i + j.val)
    (hi : rowBase base len i + j.val < rowBase base len l + len) : i = l := by
  apply Fin.ext
  rcases lt_trichotomy i.val l.val with lt | eq | gt
  · have h := Nat.mul_le_mul_right len lt
    rw [Nat.succ_mul] at h
    unfold rowBase at lo
    omega
  · exact eq
  · have h := Nat.mul_le_mul_right len gt
    rw [Nat.succ_mul] at h
    unfold rowBase at hi
    omega

/-- No record word is a write target, even transiently or when its old
value happens to be the exact value being copied. -/
theorem no_record_write (b : Layout W a n k x.xs.length (x.first+last))
    (wr : WritePrefix P s x.ticks (writes a.vec n k)) {j : ℕ} (hj : j < x.ticks)
    (hu : u ∈ (run P j s).support) (live : u.halted = false)
    {op : Instr} (fetch : P[u.pc]? = some op) (i : Fin x.xs.length) (l : Fin (n-k)) :
    writeTarget u.mem op ≠ some (rowBase a.table (n-k) i + l.val) := by
  have mem := mem_rg.mp (record_mem a.table i l)
  exact fun hit => outside b.tableHigh b.apart mem.1 mem.2 (wr j hj u hu live op fetch _ hit)

theorem probe_mem {A : Fin N → ℕ} {base addr : ℕ} {t : Option (Fin (Weights.Pure.total A))}
    (hit : addr ∈ (PickTicket.searchReads base A t).map Prod.fst) :
    addr ∈ rg base N := by
  cases t with
  | none => cases hit
  | some t =>
    obtain ⟨⟨l,v⟩,mem,rfl⟩ := List.mem_map.mp hit
    rw [PickTicket.searchReads,Lookup.probes,Ticket.loadLog_mem] at mem
    obtain ⟨i,_,rfl,_⟩ := mem
    rw [mem_rg]
    exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left i.isLt _⟩

/-- With distinct source regions, the host fetches a load at this field
exactly when i is the returned row and v is its original signed value.
No separation between read-only regions is needed for the path itself. -/
theorem loaded_record_iff (b : Layout W a n k x.xs.length (x.first+last)) (h : Resident x a s.mem)
    (arrays : Disjoint (rg a.table (x.xs.length*(n-k))) (rg a.sums x.xs.length))
    (tags : Disjoint (rg a.table (x.xs.length*(n-k))) (rg a.src x.first))
    (trace : Ticket.Executed P (writes a.vec n k) s x.ticks (x.reads a))
    (i : Fin x.xs.length) (j : Fin (n-k)) (v : ℤ) :
    Ticket.Loaded P s x.ticks (rowBase a.table (n-k) i + j.val) v ↔
      i = x.index ∧ v = x.xs.get i j := by
  let addr := rowBase a.table (n-k) i + j.val
  have val {w : ℤ} (load : Ticket.Loaded P s x.ticks addr w) : w = x.xs.get i j := by
    obtain ⟨l,hl,y,hy,_,_,_,_,_,value⟩ := load
    have fixed := h.frame b (trace.writes.frame l hl.le y hy)
    exact value.symm.trans (CenterRAM.coord_fields.mp (fixed.records i) j)
  have mem := record_mem a.table i j
  have exclusive := Finset.disjoint_left.mp arrays mem
  constructor
  · intro load
    refine ⟨?_,val load⟩
    have hit := List.mem_map_of_mem (f := Prod.fst) ((trace.loaded_iff _ _).mp load)
    rw [x.read_addresses,List.mem_cons,List.mem_append,List.mem_append] at hit
    rcases hit with eq | ((tag | probe) | record)
    · apply False.elim
      apply exclusive
      rw [mem_rg]
      have := x.pos
      simp only at eq
      omega
    · apply False.elim
      apply Finset.disjoint_left.mp tags mem
      rw [List.mem_range'_1] at tag
      rw [mem_rg]
      have le : PickTicket.used (Suffix.total x.tab) (Weights.blocks x.front) *
          Nat.clog 2 (Suffix.total x.tab) ≤ x.first :=
        Nat.mul_le_mul_right _ (PickTicket.used_le _)
      simp only at tag
      omega
    · exact False.elim (exclusive (probe_mem probe))
    · rw [List.mem_reverse,List.mem_range'_1] at record
      exact record_index j record.1 record.2
  · rintro ⟨rfl,rfl⟩
    have found : addr ∈ (x.reads a).map Prod.fst := by
      rw [x.read_addresses,List.mem_cons,List.mem_append]
      right
      right
      rw [List.mem_reverse,List.mem_range'_1]
      exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩
    obtain ⟨⟨l,w⟩,hit,eq⟩ := List.mem_map.mp found
    change l = addr at eq
    subst l
    have load := (trace.loaded_iff _ _).mpr hit
    rwa [val load] at load

end CVPRelease.PickRow
