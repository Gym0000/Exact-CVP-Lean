import ExactCVP.ReleaseTrimRAMIndexLog

/-! Each copy iteration has exactly three indirect accesses, all in the
same surrounding program. The lookup, source word and destination can be
read off from the log at their exact instruction offsets. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)
open Edge (Observed Log loopLog loopLog_length)
open Chunks (Access Follows indirect blockLog)
open LinftySVP.Algorithm.Structured (At fragment)
open RSA.Machine.Primitives

variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}
variable {src dst n : ℕ} {Z : IntTable u n} {is : List (Fin u)}

def wordLog (c : Params) (src dst : ℕ) (Z : IntTable u n) (is : List (Fin u))
    (i : Fin (is.length*n)) : Log :=
  [none,none,none,none,none,
    some (.read (c.ids+i.divNat.val) ((is.get i.divNat).val : ℤ)),
    none,none,none,
    some (.read (src+(is.get i.divNat).val*n+i.modNat.val) (payload Z is i)),
    none,none,some (.write (dst+i.val) (payload Z is i))]

def gatherLog (c : Params) (src dst : ℕ) (Z : IntTable u n) (is : List (Fin u)) : Log :=
  [none,none] ++ loopLog (fun i => wordLog c src dst Z is i.rev) (is.length*n) le_rfl

def trimLog (c : Params) (src dst : ℕ) (f : Fin u → ℤ) (Z : IntTable u n) : Log :=
  indexLog c f ++ gatherLog c src dst Z (selected c f)

theorem gatherLog_length (c : Params) (src dst : ℕ) (Z : IntTable u n) (is : List (Fin u)) :
    (gatherLog c src dst Z is).length = gatherTicks is.length n := by
  rw [gatherLog, List.length_append, loopLog_length (ticks := 13) (fun _ => rfl)]
  rfl

theorem trimLog_length (c : Params) (src dst : ℕ) (f : Fin u → ℤ) (Z : IntTable u n) :
    (trimLog c src dst f Z).length = ticks c f n := by
  rw [trimLog, List.length_append, indexLog_length, gatherLog_length]
  rfl

theorem lookup_accesses (high : 258 ≤ c.ids) (d : Copying c src dst Z is (k+1) s)
    (i : Fin (is.length*n)) (idx : i.val + (k+1) = is.length*n) :
    Observed (block decodeOps) s [none,none,none,none,none,
      some (.read (c.ids+i.divNat.val) ((is.get i.divNat).val : ℤ))] := by
  apply Observed.ops _ (by simp [decodeOps, lower])
  have offset : s 50 - s 51 = (i.val : ℤ) := by rw [d.size, d.rem]; omega
  have div := (decode_math i).2.1
  let j := i.divNat
  change (i.val : ℤ) / n = (j.val : ℤ) at div
  change _ = [none,none,none,none,none,some (Access.read (c.ids+j.val) ((is.get j).val : ℤ))]
  have eff : ((c.ids : ℤ)+(i.val : ℤ)/n).toNat = c.ids+j.val := by rw [div]; omega
  have ne52 : c.ids+j.val ≠ 52 := by omega
  have ne53 : c.ids+j.val ≠ 53 := by omega
  have ne54 : c.ids+j.val ≠ 54 := by omega
  simp [decodeOps, blockLog, lower, Op.instruction, Op.eval, indirect, Finsupp.update_apply,
    offset, d.input.rows.stride, d.input.base, eff, ne52, ne53, ne54, d.input.ids _ j.isLt]

theorem transfer_accesses (high : 258 ≤ src) (rows : Rows src dst Z s)
    (a : ℕ) (j : Fin u) (r : Fin n)
    (off : s 52 = (a : ℤ)) (id : s 53 = (j.val : ℤ)) (col : s 54 = (r.val : ℤ)) :
    Observed (block copyOps) s [none,none,none, some (.read (src+j.val*n+r.val) (Z j r)),
      none,none,some (.write (dst+a) (Z j r))] := by
  apply Observed.ops _ (by simp [copyOps, lower])
  have eff : ((src : ℤ)+j.val*n+r.val).toNat = src+j.val*n+r.val := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast]
  have addr : ((dst : ℤ)+a).toNat = dst+a := by omega
  have ne : src+j.val*n+r.val ≠ 53 := by omega
  simp [copyOps, blockLog, lower, Op.instruction, Op.eval, indirect, Finsupp.update_apply,
    rows.source, rows.stride, rows.dest, off, id, col, eff, addr, ne, rows.data j r]

theorem word_accesses (l : TableLayout W c src dst u n w) (i : Fin (is.length*n))
    (h : Copying c src dst Z is (i.val+1) s) :
    Observed copyBody s (wordLog c src dst Z is i.rev) := by
  have idx : i.rev.val + (i.val+1) = is.length*n := by simp only [Fin.rev]; omega
  obtain ⟨m, path, d⟩ := decode_exact l h i.rev idx
  exact (lookup_accesses l.idsHigh h i.rev idx).seq path rfl
    (transfer_accesses l.srcHigh d.cursor.input.rows i.rev.val (is.get i.rev.divNat)
      i.rev.modNat d.offset d.id d.col)

theorem gather_accesses (l : TableLayout W c src dst u n w) (fit : FitsTable w Z)
    (h : CopyInput c src dst Z is s) : Observed gatherText s (gatherLog c src dst Z is) := by
  obtain ⟨m, path, start⟩ := init_copy_exact l h
  have log : Observed (block copyInit) s [none,none] :=
    Observed.ops _ (by simp [copyInit, lower]) rfl
  exact log.seq path rfl (Observed.countdown (reg := r[51]) (I := Copying c src dst Z is)
    (f := fun i : Fin (is.length*n) => wordLog c src dst Z is i.rev)
    (ticks := 13) (fun _ => rfl) (fun _ _ inv => inv.rem) (fun _ _ inv => inv.control l)
    (fun _ _ lt inv => copy_step l fit lt inv) (fun i _ inv => word_accesses l i inv) start)

/-- Complete tick-indexed characterization of every indirect instruction,
including empty tables, rejected counts and zero columns. -/
theorem trim_accesses (l : TableLayout W c src dst u n w) (h : Input c f s) (fit : Bounds c f w)
    (rows : Rows src dst Z s) (values : FitsTable w Z) :
    Observed trimText s (trimLog c src dst f Z) := by
  obtain ⟨m, path, ix⟩ := index_exact l.toLayout h fit
  have copy : CopyInput c src dst Z (selected c f) m :=
    ⟨rows.keep_index l path.frame, selected_le .., ix.ids, ix.ready.one, ix.count, ix.ready.input.ids⟩
  exact (index_accesses l.toLayout h fit).seq path (indexLog_length ..) (gather_accesses l values copy)

#print axioms trim_accesses
end CVPRelease.TrimRAM
