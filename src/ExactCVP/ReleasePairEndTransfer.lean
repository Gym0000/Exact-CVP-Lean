import ExactCVP.ReleasePairEndCode

/-! # Ten independent copies and two unbounded schedule literals -/
namespace CVPRelease.PairEnd

open LinftySVP.Algorithm (Memory State Program bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open OrientFork (Request Raw Registers)
open OrientSwitch (High)
open ScheduleRAM (Checked window)
open FlagImage (Local)

variable {m n i : ℕ} {r : Request m n} {u v t : Memory} {s : State} {P : Program}

def width (r : Request m n) :=
  m.size + n.size + r.u.size + r.v.size + r.F.size + r.c.q.size + r.c.h.size

def transferFee (r : Request m n) := (28 + (width r + 12)^2)*13

theorem mem_writes : i ∈ writes ↔ i = 20 ∨ 120 ≤ i ∧ i ≤ 131 := by
  simp only [writes, Finset.mem_insert, Finset.mem_Ico]
  omega

theorem valid : Transfers.valid links := by
  simp [Transfers.valid, links, Transfers.dest, Transfers.src, List.nodup_cons]

theorem subset : Transfers.touched links ⊆ writes := by
  intro i hi
  simp [Transfers.touched, Transfers.writes, Transfers.dest, links] at hi
  rw [mem_writes]
  omega

theorem Entry.high (a : Entry r u) : High r :=
  ⟨a.layout.xs.high, a.layout.ys.high, a.layout.shift.high,
   a.layout.matrix.high, a.layout.target.high⟩

theorem Entry.free (a : Entry r u) : 265 ≤ r.F := a.layout.high

/-- Transport the original arrays across any endpoint change confined to
scratch and the new allocation. This also applies after popping the link. -/
theorem Entry.raw (a : Entry r u) (pos : 0 < r.c.q) {f : ℕ} (le : r.F ≤ f)
    (bank : Registers { r with F := f } v)
    (same : ∀ i, 265 ≤ i → i < r.F → v i = u i) : Raw { r with F := f } v := by
  have data := a.arrays.keep a.layout same
  have below {p k : ℕ} (h : DenseFeed.Region r.F p k) : OrientFork.Below f p k :=
    ⟨le_trans (by decide) h.high, h.bound.trans le⟩
  exact ⟨pos, ⟨below a.layout.xs, below a.layout.ys, below a.layout.shift,
    below a.layout.matrix, below a.layout.target⟩, bank,
    data.xs, data.ys, data.shift, data.matrix, data.target⟩

theorem Entry.bounded (a : Entry r u) : Transfers.bounded links (width r) u := by
  have word {i x : ℕ} (eq : u i = (x : ℤ)) (b : x.size ≤ width r) :
      bits (u i) ≤ width r := by rw [eq]; exact b
  have top : r.F.size ≤ width r := by unfold width; omega
  have base {p k : ℕ} (h : DenseFeed.Region r.F p k) : p.size ≤ width r :=
    (Nat.size_le_size ((Nat.le_add_right ..).trans h.bound)).trans top
  have h := a.ports
  simp only [Transfers.bounded, links, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨word h.rows (by unfold width; omega), word h.cols (by unfold width; omega),
    word h.countX (by unfold width; omega), word h.countY (by unfold width; omega),
    word h.left (base a.layout.xs), word h.right (base a.layout.ys),
    word h.shift (base a.layout.shift), word h.free top,
    word h.matrix (base a.layout.matrix), word h.target (base a.layout.target)⟩

theorem constants (r : Request m n) (v : Memory) :
    ∃ t, Checked (width r) (parameters r.c) v t {122,123} ∧
      t 122 = (r.c.q : ℤ) ∧ t 123 = (r.c.h : ℤ) := by
  have q : addressBits r.c.q ≤ ((window (width r)).env 0).width :=
    ScheduleRAM.wide (by unfold width; omega)
  have h : addressBits r.c.h ≤ ((window (width r)).env 0).width :=
    ScheduleRAM.wide (by unfold width; omega)
  refine ⟨_, ⟨?_, ?_, rfl⟩, ?_⟩
  · simp [parameters, safeBlock, safeOp, lower, instruction, operands, memoryAddresses, q, h]
    simp [window]
  · simp [parameters, writesIn, lower, writeAddress]
  · simp [parameters, evalBlock, lower, eval, Finsupp.update_apply]

theorem registers (a : Ports r u) (h : Transfers.loaded links u v)
    (same : SameOutside {122,123} v t) (q : t 122 = (r.c.q : ℤ))
    (c : t 123 = (r.c.h : ℤ)) : Registers r t := by
  simp only [Transfers.loaded, links, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true] at h
  obtain ⟨rows, cols, x, y, l, g, sh, f, mat, tgt⟩ := h
  refine ⟨?_, ?_, q, c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [same _ (by decide)]
  exacts [rows.trans a.rows, cols.trans a.cols, x.trans a.countX, y.trans a.countY,
    l.trans a.left, g.trans a.right, sh.trans a.shift, f.trans a.free,
    mat.trans a.matrix, tgt.trans a.target]

structure Installed (r : Request m n) (u v : Memory) : Prop where
  raw : Raw r v
  high : High r
  clean : Guest.Clean r.F v
  frame : SameOutside writes u v

theorem checked (a : Entry r u) (pos : 0 < r.c.q) :
    ∃ t, Checked (width r) (ops r.c) u t writes ∧ Installed r u t := by
  obtain ⟨v, copy, load⟩ := Transfers.prepare valid a.bounded
  obtain ⟨t, tail, q, h⟩ := constants r v
  have reg := registers a.ports load tail.frame q h
  have run := (copy.enlarge subset).append (tail.enlarge (by decide))
  have above (j : ℕ) (hj : 265 ≤ j) := run.frame j (by rw [mem_writes]; omega)
  exact ⟨t, run, a.raw pos le_rfl reg (fun i lo _ => above i lo), a.high,
    fun i hi => (above i (a.free.trans hi)).trans (a.clean i hi), run.frame⟩

theorem handoff_runs (a : Entry r u) (pos : 0 < r.c.q) :
    Runs (window (width r)) (handoff r.c) u 13 writes (Installed r u) ∧
    PrefixIn (handoff r.c) u 13 writes := by
  obtain ⟨_, c, out⟩ := checked a pos
  exact ⟨c.runs rfl out, (c.exactRun rfl).writes⟩

theorem transfer (a : Entry r s.mem) (pos : 0 < r.c.q) (live : s.halted = false)
    (here : Guest.Placed P s.pc (ScheduleRAM.code (handoff r.c) s.pc)) :
    ∃ z, ScheduleRAM.Return P (ops r.c) (width r) 13 writes s z ∧
      Installed r s.mem z.mem ∧ Local P s z (transferFee r) := by
  obtain ⟨_, c, out⟩ := checked a pos
  obtain ⟨z, path, eq⟩ := c.placed (n := 13) rfl rfl (by decide) rfl live here
  refine ⟨z, path, eq.symm ▸ out, ⟨13, ?_, path.run_eq⟩, path.paid, path.live⟩
  exact Nat.le_mul_of_pos_left _ (by omega)

#print axioms valid
#print axioms Entry.raw
#print axioms Entry.bounded
#print axioms checked
#print axioms handoff_runs
#print axioms transfer
end CVPRelease.PairEnd
