import ExactCVP.ReleaseFullTileTiles

/-! # Full prologue and composable returning certificate -/
namespace CVPRelease.FullTile

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable RowAt)
open Split (IntTable)


/-- A fixed image. The only parameter of its flat program is the PC. -/
def text : Text := .seq setup (.seq pads tiles)
def code (pc : ℕ) : Program := fragment ctl (lowered text) pc
def ticks (T d : ℕ) := 13 + (padsTicks T d + tilesTicks T d)
def writes (h T d : ℕ) := setupWrites ∪ changes h (triple (T*d) + triple (T*T))

theorem pad_size : (lowered padText).size = 29 := rfl
theorem text_size : (lowered text).size = 232 := rfl
theorem deterministic : coinFree (lowered text) = true := rfl
theorem code_length (pc : ℕ) : (code pc).length = 232 := by
  rw [code,fragment_length,text_size]

theorem mem_writes {i h T d : ℕ} :
    i ∈ writes h T d ↔
      (20 ≤ i ∧ i < 30) ∨ (120 ≤ i ∧ i < 125) ∨ (200 ≤ i ∧ i ≤ 205) ∨
      i = 210 ∨ i = 212 ∨ i = 254 ∨ i = 256 ∨ h ≤ i ∧ i < base h T d := by
  rw [writes,Finset.mem_union,mem_setupWrites,mem_changes,base,src]
  omega

variable {a b c d T w : ℕ} {l : Locations} {m u : Memory}
  {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}


theorem Input.keep (a0 : Input l w J g m)
    (fr : SameOutside (writes l.pad T d) m u) : Input l w J g u := by
  have hi := a0.layout.high
  refine ⟨a0.pos,a0.layout,a0.bounds,a0.original.keep a0.layout ?_ ?_,?_⟩
  · intro i lo up
    exact fr _ (by rw [mem_writes]; omega)
  · intro i lo up
    exact fr _ (by rw [mem_writes]; omega)
  · intro i ge
    have lower : l.pad ≤ base l.pad T d :=
      (show l.pad ≤ src l.pad T d from Nat.le_add_right ..).trans (Nat.le_add_right ..)
    exact (fr _ (by rw [mem_writes]; omega)).trans (a0.clean i ge)

/-- The returned memory can be called again, and is also a direct input
to the physical signed solver with the proved accumulator width. -/
structure Result (l : Locations) (w : ℕ) (J : Split.IntInput a b c d)
    (g : Split.BlockId a b c T) (m : Memory) : Prop where
  input : Input l w J g m
  ptrs : Pointers l.pad T d m
  padded : Padded l.pad J g m
  resident : Dock.Resident (src l.pad T d) (base l.pad T d) (Edge.accWidth w d)
    (J.weights g).ab (J.weights g).bc (J.weights g).ca m

def accessLog (l : Locations) (J : Split.IntInput a b c d) (g : Split.BlockId a b c T) :
    Edge.Log :=
  List.replicate 13 none ++ (padsLog l J g ++ tilesLog l.pad J g)

theorem accessLog_length (l : Locations) (J : Split.IntInput a b c d)
    (g : Split.BlockId a b c T) : (accessLog l J g).length = ticks T d := by
  simp only [accessLog,List.length_append,List.length_replicate,padsLog_length,
    tilesLog_length,ticks]

theorem setup_accesses (a0 : Input l w J g m) :
    Edge.Observed setup m (List.replicate 13 none) := by
  have reg := a0.original.regs
  obtain ⟨v,path,_⟩ := padOps_exact a0.layout.high a0.pos (ceiling a b c l.pad T d w)
    reg.scratch reg.side reg.stride
  have left : Edge.Observed (block padOps) m (List.replicate 8 none) :=
    Edge.Observed.ops _ (by simp [padOps,Named.Op.lower]) rfl
  have right : Edge.Observed (block squareOps) v (List.replicate 5 none) :=
    Edge.Observed.ops _ (by simp [squareOps,Named.Op.lower]) rfl
  exact left.seq path rfl right

/-- The two intermediate memories are the exact shared stage boundaries. -/
structure Stages (l : Locations) (w : ℕ) (J : Split.IntInput a b c d)
    (g : Split.BlockId a b c T) (m v y u : Memory) : Prop where
  entry : Input l w J g m
  init : ExactRun (window a b c l.pad T d w) setup m v 13 setupWrites
  selected : Prepared l J g v
  copy : ExactRun (window a b c l.pad T d w) pads v y (padsTicks T d)
    (changes l.pad (triple (T*d)))
  ready : Prepared l J g y
  data : Padded l.pad J g y
  score : ExactRun (window a b c l.pad T d w) tiles y u (tilesTicks T d)
    (changes (src l.pad T d) (triple (T*T)))
  signed : BlockABI.SignedAt u (src l.pad T d) (J.weights g).ab (J.weights g).bc (J.weights g).ca
  copyLog : Edge.Observed pads v (padsLog l J g)
  scoreLog : Edge.Observed tiles y (tilesLog l.pad J g)

theorem stages (a0 : Input l w J g m) : ∃ v y u, Stages l w J g m v y u := by
  have lay := a0.layout
  have reg := a0.original.regs
  obtain ⟨v,init,args⟩ := setup_exact lay.high a0.pos (ceiling a b c l.pad T d w)
    reg.scratch reg.side reg.stride
  have selected : Prepared l J g v := by
    refine ⟨a0.original.keep lay ?_ ?_,args⟩ <;>
      intro i lo up <;> exact init.frame _ (by rw [mem_setupWrites]; omega)
  obtain ⟨y,copy,data,copyLog⟩ := pads_exact a0.pos lay a0.bounds selected
  have ready := selected.keep lay le_rfl copy.frame
  obtain ⟨u,score,signed,scoreLog⟩ := tiles_exact a0.pos lay a0.bounds ready data
  exact ⟨v,y,u,a0,init,selected,copy,ready,data,score,signed,copyLog,scoreLog⟩

variable {v y : Memory}

theorem Stages.full (e : Stages l w J g m v y u) :
    ExactRun (window a b c l.pad T d w) text m u (ticks T d) (writes l.pad T d) :=
  (e.init.enlarge Finset.subset_union_left).seq
    ((join e.copy e.score).enlarge Finset.subset_union_right)

/-- Every indirect address and every transferred word, in order, including
the three full tile schedules in their cyclic orientations. -/
theorem Stages.accesses (e : Stages l w J g m v y u) :
    Edge.Observed text m (accessLog l J g) :=
  (setup_accesses e.entry).seq e.init rfl (e.copyLog.seq e.copy (padsLog_length ..) e.scoreLog)

theorem Stages.result (e : Stages l w J g m v y u) : Result l w J g u := by
  have kept := e.entry.keep e.full.frame
  have hs : l.pad ≤ src l.pad T d := Nat.le_add_right ..
  have ptrs := (e.ready.keep kept.layout hs e.score.frame).ptrs
  have data := e.data.keep kept.layout.high le_rfl e.score.frame
  obtain ⟨x,y,z⟩ := kept.bounds.signed g
  refine ⟨kept,ptrs,data,Dock.resident kept.pos (kept.layout.high.trans hs) ?_
    ptrs.dock.dim ptrs.dock.srcPtr ptrs.dock.basePtr e.signed x y z kept.clean⟩
  rw [base_eq]

theorem exact_run (a0 : Input l w J g m) :
    ∃ u, ExactRun (window a b c l.pad T d w) text m u (ticks T d) (writes l.pad T d) ∧
      Result l w J g u := by
  obtain ⟨_,_,u,e⟩ := stages a0
  exact ⟨u,e.full,e.result⟩

/-- Library interface with the exact dynamic instruction count. -/
theorem runs (a0 : Input l w J g m) :
    Runs (window a b c l.pad T d w) text m (ticks T d) (writes l.pad T d) (Result l w J g) := by
  obtain ⟨_,path,out⟩ := exact_run a0
  exact path.runs out

#print axioms text
#print axioms code
#print axioms ticks
#print axioms writes
#print axioms deterministic
#print axioms stages
#print axioms Stages.accesses
#print axioms Stages.result
#print axioms runs

end CVPRelease.FullTile
