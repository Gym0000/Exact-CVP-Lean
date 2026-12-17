import ExactCVP.ReleaseTreeHeadCacheCode

/-! # Shared integer chart data and exact bounds for the descending scan -/

namespace CVPRelease.TreeHead.Cached

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)
open ShearRAM (rowLen batchText batchWrites batchTicks)

variable {d r D c : ℕ} {a : Args} {q : Request d r D c} {M : Maps (15*d) r}
    {m u v : Memory} {P : Program} {s t z : State}

variable {w : ℕ}

def ptr (a : Args) (d r c : ℕ) : ShearRAM.Pointers :=
  ⟨a.rows,a.rows+c*(15*d+r),(a.draw d r).square,(a.draw d r).next⟩

def bases (a : Args) (d r c : ℕ) : LeafPorts.Bases :=
  ⟨a.sums,a.table,(a.draw d r).next,a.qs,(a.draw d r).square,
   (a.draw d r).next + c*rowLen (15*d+r)⟩

def batch (a : Args) (q : Request d r D c) (M : Maps (15*d) r) (pc : ℕ) :=
  LeafPorts.job (keyed q M) (bases a d r c) a.k (pc+273)

def cache (q : Request d r D c) := LevelReuse.prepare q.A q.t

/-- The chart consists of integer Gram projections. The reader and the
stored data refer to no future matrix. -/
structure Chart (a : Args) (q : Request d r D c) (m : Memory) : Prop where
  high : 257 < a.rows
  room : a.rows+c*(15*d+r)+c ≤ a.p
  lines : WordsAt m a.rows (zm (ShearRAM.cacheLines (cache q) q.hk))
  targets : WordsAt m (a.rows+c*(15*d+r)) (vw (ShearRAM.cacheTargets (cache q) q.hk))

/-- Use a finite maximum to avoid an external word bound hypothesis. -/
def cacheBits (q : Request d r D c) :=
  Finset.univ.sup fun i : Fin c =>
    max (bits ((cache q).target (i.castLE q.hk)))
      (Finset.univ.sup fun j => bits ((cache q).entries (i.castLE q.hk) j))

theorem cache_fits (q : Request d r D c) (i : Fin c) :
    (∀ j, bits ((cache q).entries (i.castLE q.hk) j) ≤ cacheBits q) ∧
      bits ((cache q).target (i.castLE q.hk)) ≤ cacheBits q := by
  have h : max (bits ((cache q).target (i.castLE q.hk)))
      (Finset.univ.sup fun j => bits ((cache q).entries (i.castLE q.hk) j)) ≤ cacheBits q :=
    Finset.le_sup (f := fun i : Fin c => max (bits ((cache q).target (i.castLE q.hk)))
      (Finset.univ.sup fun j => bits ((cache q).entries (i.castLE q.hk) j))) (Finset.mem_univ i)
  exact ⟨fun j => (Finset.le_sup (f := fun j => bits ((cache q).entries (i.castLE q.hk) j))
    (Finset.mem_univ j)).trans ((le_max_right ..).trans h),(le_max_left ..).trans h⟩


theorem grow (a : Args) (d r : ℕ) : a.p ≤ (a.draw d r).next := by
  rw [MatrixDraw.Params.next_eq]
  exact ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)

theorem layout (b : Fit a q) (M : Maps (15*d) r) :
    LeafPorts.Layout (keyed q M) (bases a d r c) := by
  exact b.layout M ((lt_of_lt_of_le (by decide) b.high).trans_le (grow a d r))
    le_rfl (Nat.le_add_right ..)

theorem Chart.separated (h : Chart a q m) (b : Fit a q) :
    ShearRAM.Separated (ptr a d r c) (15*d+r) c := by
  have grow' := grow a d r
  have hi : 257 < a.p := lt_of_lt_of_le (by decide) b.high
  have toMat : a.p ≤ (a.draw d r).square := Nat.le_add_right ..
  have old := h.room.trans grow'
  exact ⟨h.high,h.high.trans_le (Nat.le_add_right ..),hi.trans_le toMat,
    hi.trans_le grow',.inl ((Nat.le_add_right ..).trans old),.inl old,
    .inl (matrix_end a d r)⟩

def width (a : Args) (q : Request d r D c) :=
  cacheBits q + a.j + 2 + (a.draw d r).next.size

def window (a : Args) (q : Request d r D c) :=
  ShearRAM.window (ptr a d r c) (15*d+r) (width a q) c

theorem sizes (h : Valid a q) (M : Maps (15*d) r) (i : Fin c) :
    ShearRAM.Fits (ShearRAM.atRow (cache q) (Shear.T M q.J) q.hk i) (width a q) := by
  apply ShearRAM.level_fits h.full
  obtain ⟨line,t⟩ := cache_fits q i
  refine ⟨fun j => (line j).trans ?_,t.trans ?_,fun l j =>
    (ShearRAM.shear_word M q.J l j).trans ?_⟩
  · unfold width
    omega
  · unfold width
    omega
  · rw [h.level]
    unfold width ShearRAM.shearBits
    omega

theorem pointerBits (data : Chart a q m) : ShearRAM.PointerBits (ptr a d r c) (width a q) := by
  have small {i : ℕ} (hi : i ≤ (a.draw d r).next) : i.size ≤ width a q :=
    (Nat.size_le_size hi).trans (Nat.le_add_left ..)
  have hi := data.room.trans (grow a d r)
  exact ⟨small ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hi)),
    small ((Nat.le_add_right ..).trans hi),small ((Nat.le_add_right ..).trans
      (matrix_end a d r)),small le_rfl⟩

def setupB (a : Args) (d r c : ℕ) := setupWidth (15*d+r) c (a.draw d r).next

abbrev SetupRun (a : Args) (d r c : ℕ) (P : Program) (s t : State) :=
  ScheduleRAM.Return P setupOps (setupB a d r c) 12 setupWrites s t

structure Prepared (a : Args) (q : Request d r D c) (M : Maps (15*d) r)
    (m u : Memory) : Prop where
  kept : Kept a q M m u
  input : ShearRAM.BatchInput (ptr a d r c) (cache q) (Shear.T M q.J) q.hk u
  regs : (LeafPorts.params (keyed q M) (bases a d r c) a.k).Regs u

theorem prepare (h : Entry a q m) (data : Chart a q m) (kept : Kept a q M m s.mem)
    (rgs : (LeafPorts.params (keyed q M) (a.bases d r) a.k).Regs s.mem)
    (live : s.halted = false)
    (site : Guest.Placed P s.pc (ScheduleRAM.code (block setupOps) s.pc)) :
    ∃ t, SetupRun a d r c P s t ∧ Prepared a q M m t.mem := by
  have b := h.fit
  have old : a.rows ≤ (a.draw d r).next :=
    b.rows.trans (grow a d r)
  have prior : (a.draw d r).square ≤ (a.draw d r).next :=
    (Nat.le_add_right ..).trans (matrix_end a d r)
  obtain ⟨u,checked,ins⟩ := setup_checked (n := 15*d+r) (c := c) rgs.rank rgs.cut rgs.rows
    rgs.mat kept.resident.pointers.free old prior
  obtain ⟨t,run,eq⟩ := checked.placed (n := 12) rfl rfl (by decide) rfl live site
  subst u
  have fr := run.frame
  have K := kept.keep b.high (fun i lo hi => fr i (by rw [mem_setup]; omega))
    (fun i lo _ => fr i (by rw [mem_setup]; omega))
  have lines := K.earlier.words b.rowsHigh ((Nat.le_add_right ..).trans data.room)
    (ShearRAM.matrix_length _) data.lines
  have targets := K.earlier.words (b.rowsHigh.trans_le (Nat.le_add_right ..)) data.room
    List.length_ofFn data.targets
  have mat : WordsAt t.mem (a.draw d r).square (zm (Shear.T M q.J)) := by
    rw [h.valid.level]
    exact Edge.tableAt_iff_words.mp K.resident.matrix
  refine ⟨t,run,K,⟨ins.rank,ins.cut,ins.line,ins.target,ins.shear,ins.chart,lines,targets,mat⟩,
    ?_⟩
  constructor
  · exact (fr _ (by decide)).trans rgs.children
  · exact (fr _ (by decide)).trans rgs.sums
  · exact (fr _ (by decide)).trans rgs.table
  · exact (fr _ (by decide)).trans rgs.rank
  · exact (fr _ (by decide)).trans rgs.orig
  · exact ins.free
  · exact ins.rows
  · exact (fr _ (by decide)).trans rgs.mat
  · exact (fr _ (by decide)).trans rgs.batch
  · exact (fr _ (by decide)).trans rgs.cut
  · exact (fr _ (by decide)).trans rgs.pairs
  · exact (fr _ (by decide)).trans rgs.stride

#print axioms cacheBits
#print axioms layout
#print axioms sizes
#print axioms prepare
end CVPRelease.TreeHead.Cached
