import ExactCVP.ReleaseMatrixDrawPair

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

namespace Tests
open scoped ENNReal

/-- Dirty scratch, allocation and first unused word. Only four cells have
values taken from the parameters. -/
def cell (a : Params) (q : ℕ) : ℤ :=
  if q = 100 then a.d else if q = 101 then a.m else if q = 102 then a.j
  else if q = 113 then a.p else -987654321

noncomputable def dirty (a : Params) : Memory :=
  Finsupp.onFinset (Finset.range (a.next+300))
    (fun i => if i < a.next+300 then cell a i else 0)
    (by intro i h; rw [Finset.mem_range]; by_contra hn; simp [hn] at h)

noncomputable def start (a : Params) (pc : ℕ) : State :=
  ⟨pc,dirty a,false,37,0⟩

def caller (t : Text) (pc : ℕ) : Program :=
  List.replicate pc .halt ++ (TapeRAM.image t pc ++ [.halt,.halt])

theorem installed (t : Text) (pc : ℕ) :
    At (caller t pc) pc (TapeRAM.image t pc) := by
  intro i hi
  unfold caller
  rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

theorem input (a : Params) : Input a (dirty a) := by
  constructor <;> simp [dirty,cell]

theorem stale (a : Params) (q : ℕ) (lo : 256 ≤ q) (up : q ≤ a.next) :
    dirty a q = -987654321 := by
  rw [dirty,Finsupp.onFinset_apply,ite_eq_left (by omega)]
  unfold cell
  split_ifs <;> omega

def Check (a : Params) (pc : ℕ) :=
  ∃ ret, Contract a (caller text pc) (start a pc) ret ∧
    ∀ M, (ret M).pc = pc+108 ∧ (ret M).mem 113 = a.next ∧
      (ret M).mem 105 = a.raw ∧ (ret M).mem a.next = -987654321 ∧
      (ret M).mem 257 = -987654321 ∧ (ret M).mem 116 = -987654321

theorem check (a : Params) (pc : ℕ) (high : 257 < a.p) : Check a pc := by
  obtain ⟨ret,h⟩ := spec (s := start a pc) high (input a) rfl (installed text pc)
  refine ⟨ret,h,fun M => ?_⟩
  have r := h.returned M
  have p := (h.drawn.resident M).pointers
  have kept := r.2.2.2.2.2.1
  have := a.next_eq
  exact ⟨r.1,p.free,p.matrix,(kept.2.2.2 _ le_rfl).trans (stale a _ (by omega) le_rfl),
    (kept.2.2.1 _ (by decide) high).trans (stale a _ (by decide) (by omega)),
    kept.2.1.trans (by change dirty a 116 = _; simp [dirty,cell])⟩

def empty : Params := ⟨0,0,0,258⟩
def rowsZero : Params := ⟨0,2,2,500⟩
def colsZero : Params := ⟨1,0,1,258⟩
def first : Params := ⟨1,1,0,300⟩
def turn : Params := ⟨1,2,3,258⟩

theorem empty_run : Check empty 0 ∧ ticks empty = 59 ∧ empty.next = 258 ∧
    empty.raw = empty.p ∧ Uses (caller text 0) (start empty 0) 59 0 := by
  have c := check empty 0 (by decide)
  refine ⟨c,rfl,rfl,rfl,?_⟩
  obtain ⟨_,h,_⟩ := c
  exact h.coins

theorem noRows : Check rowsZero 41 ∧ ticks rowsZero = 130 ∧ rowsZero.next = 506 ∧
    Uses (caller text 41) (start rowsZero 41) 130 0 := by
  have c := check rowsZero 41 (by decide)
  refine ⟨c,rfl,rfl,?_⟩
  obtain ⟨_,h,_⟩ := c
  exact h.coins

theorem noCols : Check colsZero 73 ∧ ticks colsZero = 1919 ∧ colsZero.next = 498 ∧
    Uses (caller text 73) (start colsZero 73) 1919 0 := by
  have c := check colsZero 73 (by decide)
  refine ⟨c,rfl,rfl,?_⟩
  obtain ⟨_,h,_⟩ := c
  exact h.coins

/-- The machine must use level one here. A level-zero diagonal would
instead have one at the first entry. -/
theorem levelOne : Check first 9 ∧ ticks first = 2500 ∧ first.next = 602 ∧
    ∀ M : first.Matrix, (material 1 1 0 M).diag 0 = 2 ∧
      (material 1 1 0 M).diag 13 = 1 ∧ (material 1 1 0 M).diag 15 = 1 := by
  exact ⟨check first 9 (by decide),rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩

def exampleMatrix : Maps 15 2 := fun i k => Front.bit (decide (i.val = 14 ∧ k.val = 1))

theorem lastWords {v : Memory} (r : Resident turn exampleMatrix v) :
    v 287 = 2 ∧ v 542 = 1 ∧ v 623 = 1 ∧ v 577 = 4 ∧ v 578 = 2 := by
  have t := r.tags ⟨29,by decide⟩
  have m := r.matrix ⟨14,by decide⟩ ⟨16,by decide⟩
  have u := r.raw ⟨14,by decide⟩ ⟨1,by decide⟩
  have x := r.diagonal ⟨0,by decide⟩
  have y := r.diagonal ⟨1,by decide⟩
  exact ⟨t.trans (by decide),m.trans (by decide),u.trans (by decide),
    x.trans (by decide),y.trans (by decide)⟩

theorem atom {a : Params} {pc : ℕ} (h : Check a pc) (M : a.Matrix) :
    ∃ z ∈ (run (caller text pc) (ticks a) (start a pc)).support,
      run (caller text pc) (ticks a) (start a pc) z = ((2 : ℝ≥0∞)^a.area)⁻¹ ∧
      Resident a M z.mem ∧ z.mem a.next = -987654321 := by
  obtain ⟨ret,h,saved⟩ := h
  refine ⟨ret M,h.drawn.call.physical (law_mem M),?_,h.drawn.resident M,(saved M).2.2.2.1⟩
  rw [h.physical]
  have inj : Function.Injective ret :=
    Function.LeftInverse.injective (g := readMatrix a.d a.m) (fun N => (h.drawn.resident N).read)
  exact (GDD.Prob.map_apply_of_injective _ inj _).trans (law_apply _)

/-- A full cyclic turn plus one. Test the last digit of a non-square
rectangle in all three places and both sides of the diagonal cut. -/
theorem lastBit :
    ticks turn = 3100 ∧ turn.next = 624 ∧
    ∃ z ∈ (run (caller text 37) (ticks turn) (start turn 37)).support, run (caller text 37) (ticks turn) (start turn 37) z = ((2 : ℝ≥0∞)^30)⁻¹ ∧
      z.mem 117 = 258 ∧ z.mem 118 = 288 ∧ z.mem 119 = 577 ∧ z.mem 105 = 594 ∧
      (z.mem 287 = 2 ∧ z.mem 542 = 1 ∧ z.mem 623 = 1 ∧ z.mem 577 = 4 ∧ z.mem 578 = 2) ∧
      z.mem 624 = -987654321 := by
  obtain ⟨z,hz,mass,r,tail⟩ := atom (check turn 37 (by decide)) exampleMatrix
  exact ⟨rfl,rfl,z,hz,mass,r.pointers.tape,r.pointers.shear,r.pointers.diagonal,
    r.pointers.matrix,lastWords r,tail⟩

theorem repeat_draw :
    let P := caller twice 17
    let s := start first 17
    Uses P s 5000 30 ∧
    (run P 5000 s).map (fun z => (readOld first z.mem, readMatrix 1 1 z)) =
      TapeRAM.independent (law 1 1) (law 1 1) := by
  intro P s
  obtain ⟨_,_,pair⟩ := twice_placed (s := s) (by decide : 257 < first.p) (input first) rfl
    (installed twice 17)
  exact ⟨pair.coins,pair.joint⟩

end Tests

end CVPRelease.MatrixDraw
