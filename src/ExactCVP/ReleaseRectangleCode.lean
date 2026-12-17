import ExactCVP.ReleaseScheduleRAM
import ExactCVP.ReleaseArena
import ExactCVP.ReleaseRectangleLaw

/-! # The complete fixed image for one nonempty rectangular instance -/
namespace CVPRelease.Rectangle
open LinftySVP.Algorithm (Program State Memory WellFormed addressBits)
open CVPRelease.ScheduleRAM
open Adaptive (Charge)
open FullTile (Locations)
open Arena (atOffset)

variable {a b c d N w pc i p : ℕ} {J : Split.IntInput a b c d} {l : Locations}
    {H Z : Program} {s : State} {xs : List (Idx a b c N)} {g : Idx a b c N}

def stop (pc : ℕ) (Z : Program) := pc + 8 + (926 + 16*Z.length) + 5 + 1

def spin (pc : ℕ) (Z : Program) : Program :=
  headerCode ++ (BlockVisit.code (pc+8) Z ++ (epilogueCode ++ [.jmpPos 150 pc]))

def core (pc : ℕ) (Z : Program) : Program :=
  spin pc Z ++ Incumbent.extractCode (stop pc Z)

def program (pc : ℕ) (Z : Program) : Program := prologueCode ++ core (pc+24) Z

theorem spin_end (pc : ℕ) (Z : Program) : pc + (spin pc Z).length = stop pc Z := by
  simp only [spin,List.length_append,BlockVisit.size,show headerCode.length = 8 from rfl,
    show epilogueCode.length = 5 from rfl,List.length_cons,List.length_nil,stop]
  omega

theorem length (pc : ℕ) (Z : Program) : (program pc Z).length = 970 + 16*Z.length := by
  have h := spin_end (pc+24) Z
  unfold stop at h
  simp only [program,core,List.length_append,Incumbent.extractCode_length,
    show prologueCode.length = 24 from rfl]
  omega

structure Sites (H : Program) (pc : ℕ) (Z : Program) : Prop where
  header : Guest.Placed H pc headerCode
  visit : Guest.Placed H (pc+8) (BlockVisit.code (pc+8) Z)
  advance : Guest.Placed H (pc+8+(926+16*Z.length)) epilogueCode
  back : H[pc+8+(926+16*Z.length)+5]? = some (.jmpPos 150 pc)
  extract : Guest.Placed H (stop pc Z) (Incumbent.extractCode (stop pc Z))

theorem sites (here : Guest.Placed H pc (core pc Z)) : Sites H pc Z := by
  unfold core at here
  have endSite := Compile.placed_right here
  rw [spin_end] at endSite
  have start := Compile.placed_left here
  unfold spin at start
  have v := Compile.placed_right start
  rw [show headerCode.length = 8 from rfl] at v
  have e := Compile.placed_right v
  rw [BlockVisit.size] at e
  have j := Compile.placed_right e
  rw [show epilogueCode.length = 5 from rfl] at j
  exact ⟨Compile.placed_left start,Compile.placed_left v,Compile.placed_left e,j 0 (by simp),endSite⟩

/-- The initial content below the start of the arena survives all visits.
The last arena may contain arbitrary previous tables and scratch. -/
structure Resident (l : Locations) (J : Split.IntInput a b c d) (N w : ℕ)
    (original : Memory) (i p : ℕ) (s : State) : Prop where
  cur : Cursor (atOffset l p) a b c d N i s.mem
  data : Sources (atOffset l p) J s.mem
  low : l.pad ≤ p
  high : p ≤ l.pad + i * Arena.stride N d w
  prior : ∀ j, 257 ≤ j → j < l.pad → s.mem j = original j
  live : s.halted = false
  well : WellFormed s

def entry (pc : ℕ) (Z : Program) (k : ℕ) : ℕ :=
  if k = 0 then stop pc Z else pc

def ready (pc : ℕ) (Z : Program) (l : Locations) (J : Split.IntInput a b c d)
    (N w : ℕ) (original : Memory) : Inv a b c N := fun todo s =>
  s.pc = entry pc Z todo.length ∧ Remaining s.mem todo ∧
  (∃ i p, Resident l J N w original i p s) ∧ ∃ q, Incumbent.Cached J q s.mem

variable {original : Memory}

theorem last (h : ready pc Z l J N w original [] s) :
    s.pc = stop pc Z ∧ s.halted = false := by
  obtain ⟨eq,_,⟨_,_,r⟩,_⟩ := h
  exact ⟨eq,r.live⟩

theorem preserve (h : Protected s.mem original) {q : Reply a b c}
    (old : Incumbent.Cached J q s.mem) : Incumbent.Cached J q original :=
  old.carry ⟨h.incumbent _ le_rfl (by decide),fun _ j lo hi => h.incumbent j (by omega) hi⟩

theorem Resident.start (r : Resident l J N w original i p s) (pos : 0 < N)
    (rows : FullTile.Bounds w J) (rest : Remaining s.mem (g::xs))
    (old : Incumbent.Cached J q s.mem) (here : Guest.Placed H s.pc headerCode) :
    ∃ t, Return H headerOps (indexWidth a b c) 8 headerWrites s t ∧
      Resident l J N w original i p t ∧ BlockVisit.Start (atOffset l p) J g w q t ∧
      (Split.schedule a b c N).drop (i+1) = xs ∧ 0 < t.mem 150 := by
  have h : Positive a b c N := ⟨J.ha,J.hb,J.hc,pos⟩
  have act : Active a b c N i s.mem := ⟨r.cur.cur,by rw [rest.length,List.length_cons]; omega⟩
  rw [← header_image s.pc] at here
  obtain ⟨t,mv,visit⟩ := header_placed h act r.live here
  have atIndex := rest.at
  have more := rest.tail
  rw [r.cur.cur.next,Int.toNat_natCast] at atIndex more
  have eq := Option.some.inj (visit.index.symm.trans atIndex)
  rw [eq] at visit
  have perm := header_protected mv.frame
  have cur := r.cur.after_header mv.frame
  have keep (j : ℕ) (hj : 256 < j) : t.mem j = s.mem j :=
    mv.frame _ (by rw [mem_headerWrites]; omega)
  have src := r.data.keep keep
  have wf := mv.move.well r.well
  have v := cur.saved
  have u := visit.block
  exact ⟨t,mv,⟨cur,src,r.low,r.high,fun j lo hi => (keep j lo).trans (r.prior j lo hi),mv.live,wf⟩,
    ⟨src.input pos rows (visit.descriptors cur.input),
      ⟨v.lenX,v.lenY,v.lenZ,v.stride,v.side,v.x,v.y,v.z,u.liftX,u.liftY,u.liftZ⟩,
      preserve perm old,mv.live,wf⟩,more,visit.active.pos⟩

#print axioms program
#print axioms Resident.start
end CVPRelease.Rectangle
