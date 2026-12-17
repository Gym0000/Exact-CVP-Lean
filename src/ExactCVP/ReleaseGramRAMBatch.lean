import ExactCVP.ReleaseGramRAMBatchMemory

/-! # Exact nested loop for all selected columns -/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open GramCore (Data)
open Edge (TableAt FitsTable)

variable {W : Window} {s u : Mem} {p q r m n w k : ℕ} {v : Column m}
  {X Y : Data m n} {d e : ℤ}

structure BatchInv (p q r : ℕ) (d e : ℤ) (v : Column m) (X Y : Data m n)
    (k : ℕ) (s : Mem) : Prop where
  data : Resident p q r d e v X (partialTable d e v X Y k) s
  cursor : Cursor q r m k s

theorem BatchInv.control (h : BatchInv p q r d e v X Y k s) (lay : BatchLayout W p q r m n) :
    BatchInv p q r d e v X Y k (s.update ctl 1) := by
  have hc : ctl ∈ batchLocal := by rw [mem_batchLocal]; exact .inr (.inr (.inr (.inr rfl)))
  refine ⟨h.data.keep lay ((SameOutside.refl _ s).update hc 1), ?_⟩
  constructor <;> simp [show ctl = 256 from rfl, Finsupp.update_apply, h.cursor.one,
    h.cursor.count, h.cursor.original, h.cursor.residual]

theorem BatchInv.round (h : BatchInv p q r d e v X Y (k+1) s)
    (lay : BatchLayout W p q r m n) (hd : ramBits d ≤ w) (he : ramBits e ≤ dotWidth w m)
    (hv : Fits w v) (hx : FitsTable w X) (hy : FitsTable w Y)
    (width : projectWidth w m ≤ (W.env 0).width) (hk : k < n) :
    ∃ u, ExactRun W batchBody s u (3+projectTicks m) (batchWrites r m n) ∧
      BatchInv p q r d e v X Y k u := by
  let i : Fin n := ⟨k, hk⟩
  obtain ⟨a, pre, cur⟩ := back_exact lay h.data.dim h.cursor hk
  have data := h.data.keep lay (pre.frame.mono Finset.subset_union_left)
  have old : RowAt a (r+i.val*m) (Y i) := by
    simpa [partialTable, i] using data.ys i
  have input : Input p (q+i.val*m) (r+i.val*m) d e v (X i) (Y i) a :=
    ⟨⟨data.dim, data.pivot, cur.original, data.vs, data.xs i⟩, cur.residual,
      data.denom, data.scale, old⟩
  obtain ⟨u, call, post⟩ := project_exact (lay.col i) input hd he hv (hx i) (hy i) width
  have new := one_column lay.rLow i data.ys call.frame post.output.ys
  have full := call.enlarge (project_sub_batch r m i)
  exact ⟨u, (pre.enlarge (cursor_sub_batch r m n)).seq full, data.replace lay full.frame new,
    cur.keep (lay.col i).rLow call.frame⟩

structure BatchResult (s : Mem) (p q r w : ℕ) (d e : ℤ) (v : Column m)
    (X Y : Data m n) (u : Mem) : Prop where
  output : BatchInput p q r d e v X (projections d e v X Y) u
  kept : Kept s u
  bound : FitsTable (projectWidth w m) (projections d e v X Y)
  done : u 26 = 0
  control : u ctl = 1

theorem batch_exact (lay : BatchLayout W p q r m n) (input : BatchInput p q r d e v X Y s)
    (hd : ramBits d ≤ w) (he : ramBits e ≤ dotWidth w m)
    (hv : Fits w v) (hx : FitsTable w X) (hy : FitsTable w Y) (width : 3*w ≤ W.width) :
    ∃ u, ExactRun W batchText s u (batchTicks m n) (batchWrites r m n) ∧
      BatchResult s p q r w d e v X Y u := by
  obtain ⟨a, init, cur⟩ := seek_exact lay input.dim input.original input.residual input.count
  have start : BatchInv p q r d e v X Y n a := by
    refine ⟨?_, cur⟩
    rw [partial_start]
    exact input.toResident.keep lay (init.frame.mono Finset.subset_union_left)
  have hc : ctl ∈ batchWrites r m n := by
    rw [mem_batchWrites]
    exact .inl (.inr (.inr (.inr (.inr rfl))))
  obtain ⟨u, path, done, control⟩ := ExactRun.countdown (r := 26) (b := batchBody)
    (I := BatchInv p q r d e v X Y) (ticks := 3+projectTicks m) lay.room hc lay.count
    (fun _ _ h => h.cursor.count) (fun _ _ h => h.control lay)
    (fun _ _ hk h => h.round lay hd he hv hx hy (project_fits lay.dim width) hk) start
  have full := (init.enlarge (cursor_sub_batch r m n)).seq path
  have output := done.data
  rw [partial_done] at output
  have orig : u 212 = (q : ℤ) := by simpa using done.cursor.original
  have res : u 213 = (r : ℤ) := by simpa using done.cursor.residual
  refine ⟨u, full, ⟨output, orig, res⟩, ?_, fun i => project_bits d he hv (hx i) (hy i),
    by simpa using done.cursor.count, control⟩
  intro i lo hi
  by_cases a : i = 212
  · subst i; exact orig.trans input.original.symm
  by_cases b : i = 213
  · subst i; exact res.trans input.residual.symm
  exact full.frame i (lay.reg i lo hi a b)

theorem batch_runs (lay : BatchLayout W p q r m n) (input : BatchInput p q r d e v X Y s)
    (hd : ramBits d ≤ w) (he : ramBits e ≤ dotWidth w m)
    (hv : Fits w v) (hx : FitsTable w X) (hy : FitsTable w Y) (width : 3*w ≤ W.width) :
    Runs W batchText s (batchTicks m n) (batchWrites r m n) (BatchResult s p q r w d e v X Y) := by
  obtain ⟨_, path, post⟩ := batch_exact lay input hd he hv hx hy width
  exact path.runs post

theorem batch_placed {P : Prog} {z : RamState} (lay : BatchLayout W p q r m n)
    (input : BatchInput p q r d e v X Y z.mem)
    (hd : ramBits d ≤ w) (he : ramBits e ≤ dotWidth w m)
    (hv : Fits w v) (hx : FitsTable w X) (hy : FitsTable w Y) (width : 3*w ≤ W.width)
    (live : z.halted = false) (here : At P z.pc (batchProgram z.pc)) :
    ∃ u, Placed W P z u batchText (batchTicks m n) (batchWrites r m n)
      (BatchResult z.mem p q r w d e v X Y) := by
  obtain ⟨_, path, post⟩ := batch_exact lay input hd he hv hx hy width
  exact place path post live here

#print axioms batch_runs
#print axioms batch_placed

end CVPRelease.GramRAM
