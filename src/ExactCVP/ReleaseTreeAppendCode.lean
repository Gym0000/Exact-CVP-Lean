import ExactCVP.ReleaseTreeAppendFrame

/-! # Fixed image, reservation and entry save -/

namespace CVPRelease.TreeAppend

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)
open TreeEdge (Args floorAddr)
open AppendRoots (cursor Controller)

variable {d r D c : ℕ} {J : Job d r D c} {a : Args} {P : Program} {s z : State}

open RouteKeysRAM.Table (bitCount bitCount_eq)

def save : List Transfers.Link := [(r[168],r[100])]

def publish : List Transfers.Link :=
  [(r[113],r[115]),(r[100],r[160]),(r[101],r[161]),(r[102],r[162]),
   (r[103],r[168]),(r[116],r[164])]

def program : Text :=
  .seq (block (Transfers.ops save)) (.seq TreeEdge.program
    (.seq AppendRoots.program (block (Transfers.ops publish))))

def image (pc : ℕ) : Program := fragment ctl (lowered program) pc

theorem size : (lowered program).size = 1637 := rfl

theorem image_length (pc : ℕ) : (image pc).length = 1637 := by
  rw [image,LinftySVP.Algorithm.Structured.fragment_length,size]

theorem sites {pc : ℕ} (code : At P pc (image pc)) :
    At P pc (Transfers.program save pc) ∧
    At P (pc+2) (TreeEdge.image (pc+2)) ∧
    At P (pc+1610) (AppendRoots.code (pc+1610)) ∧
    At P (pc+1630) (Transfers.program publish (pc+1630)) :=
  ⟨code.first,code.second.first,code.second.second.first,code.second.second.second⟩

/-- Only the PC changes at the entry to the embedded producer. -/
def inner (J : Job d r D c) : Job d r D c := {J with pc := J.pc+2}

/-- Capacity and old rows are known before any random choice. No low
controller register other than the incoming bank is needed on entry. -/
structure Reserve (J : Job d r D c) (a : Args) (xs : List (Vec (15*d+r)))
    (left : ℕ) (m : Memory) : Prop where
  high : 256 < a.acc
  count : a.prior = xs.length
  pending : a.remaining = left+1
  room : cursor a.acc xs + a.B*(15*d+r) ≤ floorAddr J
  words : WordsAt m a.acc (cw xs)

variable {xs : List (Vec (15*d+r))} {left q : ℕ} {m v : Memory}

theorem Reserve.end_le (h : Reserve J a xs left m) :
    cursor a.acc xs ≤ floorAddr J := (Nat.le_add_right ..).trans h.room

theorem Reserve.old (h : Reserve J a xs left m)
    (keep : ∀ i, 256 < i → i < floorAddr J → v i = m i) :
    WordsAt v a.acc (cw xs) := by
  intro i
  have hi := h.high
  have top := h.end_le
  have idx := i.isLt.trans_eq (AppendRoots.cw_size xs)
  unfold cursor at top
  exact (keep _ (by omega) (by omega)).trans (h.words i)

theorem mem_save : q ∈ Transfers.touched save ↔ q = 20 ∨ q = 168 := by
  simp [Transfers.touched,Transfers.writes,save,Transfers.dest]

theorem mem_publish : q ∈ Transfers.touched publish ↔
    q = 20 ∨ q = 113 ∨ q = 100 ∨ q = 101 ∨ q = 102 ∨ q = 103 ∨ q = 116 := by
  simp [Transfers.touched,Transfers.writes,publish,Transfers.dest]

/-- All leaf descriptors and occupied arrays survive the entry copy. -/
theorem save_input (b : J.Layout) (g : TreeEdge.Layout J a) (h : TreeEdge.Input J a m)
    (fr : SameOutside (Transfers.touched save) m v) : TreeEdge.Input (inner J) a v := by
  have same (i : ℕ) (ne : i ≠ 20) (ne' : i ≠ 168) := fr i (by rw [mem_save]; omega)
  have high {p : ℕ} {ws : List ℤ} (hp : 168 < p) (words : WordsAt m p ws) :
      WordsAt v p ws := fun i => (same _ (by omega) (by omega)).trans (words i)
  have bank := h.bank
  have reader := b.first.reader
  have f := h.leaf.leaf
  refine ⟨⟨(same _ (by decide) (by decide)).trans h.leaf.count,
    ⟨⟨(same _ (by decide) (by decide)).trans f.draw.base,
      (same _ (by decide) (by decide)).trans f.draw.len⟩,
    ⟨high (by decide) f.arrays.pick,(same _ (by decide) (by decide)).trans f.arrays.tablePtr,
      high (by decide) f.arrays.reverse,high (by decide) f.arrays.tail,?_,
      high (lt_trans (by decide) reader.tableHigh) f.arrays.records,
      high (lt_trans (by decide) reader.rowsHigh) f.arrays.rows,
      high (lt_trans (by decide) reader.qsHigh) f.arrays.pairs⟩,
    high (lt_trans (by decide) b.first.matrixHigh) f.matrix,
    (same _ (by decide) (by decide)).trans f.matPtr,
    (same _ (by decide) (by decide)).trans f.destPtr⟩⟩,
    ⟨(same _ (by decide) (by decide)).trans bank.dim,
      (same _ (by decide) (by decide)).trans bank.cols,
      (same _ (by decide) (by decide)).trans bank.level,
      (same _ (by decide) (by decide)).trans bank.matrix,
      (same _ (by decide) (by decide)).trans bank.quota,
      (same _ (by decide) (by decide)).trans bank.prior,
      (same _ (by decide) (by decide)).trans bank.acc,
      (same _ (by decide) (by decide)).trans bank.remaining⟩,?_⟩
  · intro i
    have := reader.sumsHigh
    exact (same (J.a.sums+i.val) (by omega) (by omega)).trans (f.arrays.sums i)
  · intro i k
    have := g.high
    exact (same (a.mat+i.val*r+k.val) (by omega) (by omega)).trans (h.raw i k)

abbrev Move (P : Program) (ls : List Transfers.Link) (w : ℕ) (s z : State) :=
  ScheduleRAM.Return P (Transfers.ops ls) w (ls.length+1) (Transfers.touched ls) s z

theorem move_route {ls : List Transfers.Link} {w : ℕ} (mv : Move P ls w s z) :
    Route P s.pc z.pc (Transfers.touched ls) s z (ls.length+1) := by
  have path := mv.checked.exactRun mv.len
  obtain ⟨u,_,ret⟩ := PickRow.returning mv.start path.steps path.frame path.writes
  have site : At P s.pc (fragment ctl (lowered (block (Transfers.ops ls))) s.pc) := mv.site
  have same := (ret.placed P site _ le_rfl).run
  rw [mv.run_eq] at same
  have eq : z = u := (PMF.mem_support_pure_iff ..).mp
    (same ▸ (show z ∈ (PMF.pure z).support from (PMF.mem_support_pure_iff ..).mpr rfl))
  subst u
  exact Route.returning ret site

structure Saved (J : Job d r D c) (a : Args) (P : Program) (s v : State) : Prop where
  move : Move P save (bitCount J.k) s v
  input : TreeEdge.Input (inner J) a v.mem
  arrivals : v.mem 168 = J.k

theorem enter (b : J.Layout) (g : TreeEdge.Layout J a) (i : TreeEdge.Input J a s.mem) (on : s.halted = false)
    (code : At P s.pc (Transfers.program save s.pc)) :
    ∃ v, Saved J a P s v := by
  have ok : Transfers.valid save := by
    simp [Transfers.valid,save,Transfers.dest,Transfers.src]
  have fit : Transfers.bounded save (bitCount J.k) s.mem := by
    simp [Transfers.bounded,save,Transfers.src,Transfers.read,i.leaf.count,bitCount_eq]
    exact le_rfl
  obtain ⟨v,r,_,out⟩ := Transfers.execute ok fit on code
  refine ⟨v,r,save_input b g i r.frame,?_⟩
  exact (out (r[168],r[100]) (by simp [save])).trans i.leaf.count

#print axioms save
#print axioms publish
#print axioms program
#print axioms image
#print axioms sites
#print axioms save_input
#print axioms move_route
#print axioms enter
end CVPRelease.TreeAppend
