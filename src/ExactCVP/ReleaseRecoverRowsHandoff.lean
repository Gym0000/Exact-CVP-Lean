import ExactCVP.ReleaseRecoverRowsPlaced

/-! # Direct handoff from Rectangle.Result

The search can use its arena above the original pad. The decoder sees the
original descriptors, and keeps both the published break and the clean
tail starting there. The integer search tables survive the destination write.
-/
namespace CVPRelease.RecoverRows

open Spec (Coeff)
open CVP.Checks.AVW.Vectors (TripleIndex)
open CVPRelease.Flow
open FullTile (Locations)
open LinftySVP.Algorithm (Program State Memory WellFormed run)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (mem_rg)

variable {a b c n q d w v B N K : ℕ} {R : Twice.Tables n a b c} {h : Coeff n}
  {p : TripleIndex a b c} {D : Arrays n a b q} {L : Bases} {l : Locations}
  {C : Twice.Cleared d n} {s t : State} {H Z : Program} {T : ℕ → ℕ}
  {x : Exit (TripleIndex a b c)}

def entry (pc : ℕ) (Z : Program) := pc + (Rectangle.program pc Z).length

/-- An absolute image with no run-time size, clock or result parameters. -/
def program (pc : ℕ) (Z : Program) : Program :=
  Rectangle.program pc Z ++ code (entry pc Z)

theorem program_length (pc : ℕ) (Z : Program) :
    (program pc Z).length = 1032 + 16*Z.length := by
  rw [program,List.length_append,Rectangle.length,length]
  omega

/-- The original search sources, in addition to the decoder inputs, must
be above the header and disjoint from the destination. -/
structure Protected (l : Locations) (L : Bases) (n a b c d : ℕ) : Prop where
  x : InputRegion l.pad l.x (a*d) L.dst n
  y : InputRegion l.pad l.y (b*d) L.dst n
  z : InputRegion l.pad l.z (c*d) L.dst n

theorem Protected.keep {m u : Memory} {J : Split.IntInput a b c d} {F : ℕ}
    (protectedRows : Protected l L n a b c d) (low : l.pad ≤ F)
    (src : ScheduleRAM.Sources (Arena.atOffset l F) J m)
    (out : Output L l.pad w D R h p m u) :
    ScheduleRAM.Sources (Arena.atOffset l F) J u := by
  have keep (base len : ℕ) (loc : InputRegion l.pad base len L.dst n)
      (j : ℕ) (hj : j ∈ rg base len) : u j = m j := by
    have hi := loc.high
    have free := Finset.disjoint_left.mp loc.free hj
    rw [mem_rg] at hj free
    exact out.frame j (by rw [mem_writes]; omega)
  exact ⟨src.layout,table_keep src.xs (keep _ _ protectedRows.x),
    table_keep src.ys (keep _ _ protectedRows.y),table_keep src.zs (keep _ _ protectedRows.z),
    out.clean F low src.clean⟩

/-- No accumulator, index tag, or temporary value needs reinitialization. -/
theorem of_result (ready : Ready L l.pad w D R h s.mem)
    (r : Rectangle.Result Z l (R.input C h) N v s x) :
    Ready L l.pad w D R h x.state.mem ∧ Incumbent.TripleAt x.value x.state.mem :=
  ⟨ready.prior r.prior,r.selected⟩

structure Handoff (H Z : Program) (l : Locations) (N v : ℕ) (C : Twice.Cleared d n)
    (L : Bases) (w : ℕ) (D : Arrays n a b q) (R : Twice.Tables n a b c)
    (h : Coeff n) (s : State) (x : Exit (TripleIndex a b c)) (t : State) : Prop where
  search : Rectangle.Result Z l (R.input C h) N v s x
  decoded : Return H L l.pad w D R h x.value x.state t
  pc : t.pc = s.pc + (program s.pc Z).length
  well : WellFormed t
  frontier : ∃ F : ℕ, t.mem 111 = (F : ℤ) ∧ l.pad ≤ F ∧ F ≤ Arena.maximum l a b c N d v ∧
    ScheduleRAM.Sources (Arena.atOffset l F) (R.input C h) t.mem
  saved : ∀ j, 257 ≤ j → j < l.pad → j ∉ rg L.dst n → t.mem j = s.mem j
  exhausted : t.mem 150 = 0
  flag : (t.mem 141 = 0 ∧ x.value = Incumbent.fallback (R.input C h)) ∨
    (t.mem 141 = 1 ∧ t.mem 145 = (R.input C h).cost x.value)

theorem handoff (ready : Ready L l.pad w D R h s.mem) (sep : Protected l L n a b c d)
    (r : Rectangle.Result Z l (R.input C h) N v s x)
    (site : Guest.Placed H (entry s.pc Z) (code (entry s.pc Z))) :
    ∃ t, Handoff H Z l N v C L w D R h s x t := by
  obtain ⟨data,sel⟩ := of_result ready r
  have base : x.state.pc = entry s.pc Z := r.pc
  obtain ⟨t,dec⟩ := placed data sel r.live (H := H) (by rw [base]; exact site)
  obtain ⟨F,ptr,low,high,src⟩ := r.frontier
  have fr := dec.result.frame
  have hi := ready.layout.dst.high
  have same := (preserve ready.layout fr).2.2.2
  refine ⟨t,r,dec,?_,dec.paid.well r.well,
    ⟨F,dec.result.frontier.trans ptr,low,high,sep.keep low src dec.result⟩,?_,
    (fr 150 (by rw [mem_writes]; omega)).trans r.exhausted,?_⟩
  · rw [dec.physical.pc,r.pc,program,List.length_append,length,Nat.add_assoc]
  · intro j lo up free
    rw [mem_rg] at free
    exact (fr j (by rw [mem_writes]; omega)).trans (r.prior j lo up)
  · rw [same 141 le_rfl (by decide),same 145 (by decide) le_rfl]
    exact r.flag

theorem Handoff.fallback (e : Handoff H Z l N v C L w D R h s x t)
    (empty : x.state.mem 141 = 0) :
    t.mem 141 = 0 ∧ Rectangle.read t.mem = (0,0,0) ∧
    read L n t.mem = R.decode h (Incumbent.fallback (R.input C h)) := by
  have zero := ((preserve e.decoded.result.data.layout e.decoded.result.frame).2.2.2
    141 le_rfl (by decide)).trans empty
  have eq := (e.flag.resolve_right (fun v => by have := v.1; omega)).2
  have sel := e.decoded.result.selected
  refine ⟨zero,?_,e.decoded.result.words.trans (congrArg (R.decode h) eq)⟩
  rw [eq] at sel
  simp [Rectangle.read,sel.x,sel.y,sel.z,Incumbent.fallback]

#print axioms entry
#print axioms program
#print axioms of_result
#print axioms handoff
#print axioms Handoff.fallback
#print axioms unitCost
#print axioms logWidth

end CVPRelease.RecoverRows
