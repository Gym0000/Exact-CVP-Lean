import ExactCVP.ReleaseChunksLoop

/-! Public composition theorems for a single block and for count followed by copy. -/

namespace CVPRelease.Chunks

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {w : Window} {m : Memory} {src dst N T : ℕ} {f : Fin N → ℤ}

/-- Facts returned to a caller. The one-past-end pointer is never dereferenced.
Register 205 is outside the copy footprint and can hold the enclosing loop limit. -/
structure Copied (src dst : ℕ) (hN : 0 < N) (b : Fin (blocks N T))
    (f : Fin N → ℤ) (u : Memory) : Prop where
  args : Args u src dst N T b.val
  source : TableAt u src f
  data : TableAt u dst (chunk hN f b)
  live : Live u 0 (cursor b T) (dst + T)
  control : u ctl = 1

/-- The countdown starts after exactly four instructions, at the selected block. -/
theorem start_stream (hN : 0 < N) (hT : 0 < T) (b : Fin (blocks N T))
    (lay : Layout w src dst N T) (args : Args m src dst N T b.val)
    (table : TableAt m src f) :
    ∃ u, Exact w (block initOps) m u 4 (copyWrites dst T) ∧ Streaming src dst hN b f T u := by
  obtain ⟨u, init, live⟩ := init_exact hN hT b lay args
  have path := init.mono (regs_subset dst T)
  refine ⟨u, path, args.keep lay path.frame, table.keep lay path.frame, ?_, ?_⟩
  · simpa using live
  · intro i hi
    omega

/-- Exact real instruction count including all jump, transfer and control writes. -/
theorem copy_exact (hN : 0 < N) (hT : 0 < T) (b : Fin (blocks N T))
    (lay : Layout w src dst N T) (args : Args m src dst N T b.val)
    (table : TableAt m src f) (wide : FitsChunk w hN b f) :
    ∃ u, Exact w copyText m u (copyTicks T) (copyWrites dst T) ∧ Copied src dst hN b f u := by
  obtain ⟨s, init, start⟩ := start_stream hN hT b lay args table
  have bound : T ≤ w.hi := (Nat.le_add_left _ dst).trans lay.dstEnd
  obtain ⟨v, path, done, ctlOne⟩ := Exact.countdown (r := 21) (body := copyBody)
    (I := Streaming src dst hN b f) (ticks := 8) lay.room (control_mem dst T) bound
    (fun _ _ inv => inv.live.remaining) (fun _ _ inv => inv.control lay)
    (fun _ _ hj inv => inv.round lay wide hj) start
  exact ⟨v, init.seq path, done.args, done.source, fun i => done.copied i i.isLt, done.live, ctlOne⟩

/-- Composable contract for copying a block from a nonempty table. Only
the selected words need fit the window. The initial output, temporaries,
control cell and all unrelated memory are arbitrary. -/
theorem copy_run (hN : 0 < N) (hT : 0 < T) (b : Fin (blocks N T))
    (lay : Layout w src dst N T) (args : Args m src dst N T b.val)
    (table : TableAt m src f) (wide : FitsChunk w hN b f) :
    Runs w copyText m (copyTicks T) (copyWrites dst T) (Copied src dst hN b f) := by
  obtain ⟨_, path, post⟩ := copy_exact hN hT b lay args table wide
  exact path.runs post

/-- A list-based interface with a uniform linear budget and payload width.
Positive tables are a special case of the signed-word interface. -/
theorem copy_words_run (hN : 0 < N) (hT : 0 < T) (b : Fin (blocks N T))
    (lay : Layout w src dst N T) (args : Args m src dst N T b.val)
    (table : WordsAt m src (List.ofFn f)) (wide : ∀ i, bits (f i) ≤ w.width) :
    Runs w copyText m (11 * (T + 1)) (copyWrites dst T) (fun u =>
      WordsAt u dst (List.ofFn (chunk hN f b)) ∧ WordsAt u src (List.ofFn f) ∧
      Args u src dst N T b.val ∧ u 205 = m 205) := by
  have fit : FitsChunk w hN b f := fun i => data_word (wide (address hN b i))
  apply (copy_run hN hT b lay args (tableAt_of_words table) fit).mono
    (Finset.Subset.refl _) (copyTicks_rate T).2
  intro u frame out
  exact ⟨out.data.words, out.source.words, out.args, frame 205 (lay.args_outside (by decide) (by decide))⟩

/-- Each scratch word is the original word at the specified physical address.
Both accesses are strictly inside the window, even in the last partial block. -/
theorem Copied.addresses {hN : 0 < N} {b : Fin (blocks N T)} {u : Memory}
    (out : Copied src dst hN b f u) (lay : Layout w src dst N T) (i : Fin T) :
    src + (address hN b i).val < w.hi ∧ dst + i.val < w.hi ∧
      u (dst + i.val) = u (src + (address hN b i).val) := by
  refine ⟨(Nat.add_lt_add_left (address hN b i).isLt src).trans_le lay.srcEnd,
    (Nat.add_lt_add_left i.isLt dst).trans_le lay.dstEnd, ?_⟩
  exact (out.data i).trans (out.source (address hN b i)).symm

theorem Copied.positive {hN : 0 < N} {b : Fin (blocks N T)} {u : Memory}
    (out : Copied src dst hN b f u) (pos : ∀ i, 0 < f i) (i : Fin T) :
    0 < u (dst + i.val) := by
  rw [out.data i]
  exact pos (address hN b i)

/-- Specialization at any instruction placement, with the actual PMF, the
instruction bounds in `Span`, charged time, and an all-prefix memory frame. -/
theorem copy_placed (hN : 0 < N) (hT : 0 < T) (b : Fin (blocks N T))
    (lay : Layout w src dst N T) (args : Args m src dst N T b.val)
    (table : TableAt m src f) (wide : FitsChunk w hN b f)
    (P : Program) (s : State) (hm : s.mem = m) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered copyText) s.pc))
    (L : ℕ) (limit : s.pc + 17 ≤ L) :
    ∃ z : State, z.pc = s.pc + 17 ∧ z.halted = false ∧ Copied src dst hN b f z.mem ∧
      Span w L P s z (copyTicks T) ∧ z.time ≤ s.time + w.unit L * (11 * (T + 1)) ∧
      WritePrefix P s (copyTicks T) (copyWrites dst T) ∧
      ∀ k ≤ copyTicks T, ∀ v ∈ (run P k s).support, SameOutside (copyWrites dst T) m v.mem := by
  obtain ⟨u, path, out⟩ := copy_exact hN hT b lay args table wide
  obtain ⟨z, mem, pc, running, spans⟩ := path.steps s hm
  have span := spans P live placed L limit
  have writes := path.writes P s hm live placed
  refine ⟨z, pc, running live, mem.symm ▸ out, span, ?_, writes, ?_⟩
  · exact span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (copyTicks_rate T).2) _)
  · intro k hk v hv
    exact hm ▸ writes.frame k hk v hv

/-- A caller may compute the enclosing loop limit and immediately stream any
valid block, retaining the limit in 205 throughout the copy. -/
def countThenCopy : Text := .seq countText copyText

theorem countThenCopy_clean : coinFree (lowered countThenCopy) = true := rfl

theorem countThenCopy_run (hN : 0 < N) (hT : 0 < T) (b : Fin (blocks N T))
    (lay : Layout w src dst N T) (args : Args m src dst N T b.val)
    (table : TableAt m src f) (wide : FitsChunk w hN b f) :
    Runs w countThenCopy m (4 + copyTicks T) (insert 205 (copyWrites dst T))
      (fun u => Copied src dst hN b f u ∧ u 205 = (blocks N T : ℤ) ∧
        bits (u 205) ≤ addressBits N ∧ b.val < (u 205).toNat) := by
  have room := lay.room
  have sn := lay.srcEnd
  have dt := lay.dstEnd
  have first := count_run hN hT (w := w) (by omega)
    (address_word (i := N) (by omega)) (address_word (i := T) (by omega)) args.length args.size
  have eq : insert 205 (copyWrites dst T) = ({20, 205} : Finset ℕ) ∪ copyWrites dst T := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, mem_copyWrites]
    omega
  rw [eq]
  apply first.seq
  rintro u frame ⟨len, size, _, count, _, _, _⟩
  have au : Args u src dst N T b.val :=
    ⟨(frame 200 (by simp)).trans args.source, (frame 201 (by simp)).trans args.target, len, size,
      (frame 204 (by simp)).trans args.index⟩
  have tu : TableAt u src f := by
    intro i
    have free := lay.srcFree _ i.isLt
    rw [mem_reserved] at free
    exact (frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans (table i)
  apply (copy_run hN hT b lay au tu wide).result
  intro v fr post
  have result := (fr 205 (lay.args_outside (by decide) (by decide))).trans count
  refine ⟨post, result, ?_, ?_⟩
  · rw [result]
    exact count_bits hN hT
  · rw [result, Int.toNat_natCast]
    exact b.isLt

end CVPRelease.Chunks
