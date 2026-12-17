import ExactCVP.ReleaseIncumbentSchedule

/-! # Adjacent update and extraction at the last block -/

namespace CVPRelease.Incumbent

open CVP.Checks.AVW.Minimum (Coord)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

variable {a b c d T X Y Z w : ℕ} {W : Window} {m u : Memory}
    {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}
    {p : TripleIndex a b c} {q : Option (TripleIndex a b c)} {o : Option (Coord T)}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {H : Program} {s t : State} {L : ℕ}

def lastText : Text := .seq text extractText
def lastCode (pc : ℕ) := fragment ctl (lowered lastText) pc

theorem last_size : (lowered lastText).size = 81 := rfl
theorem last_clean : coinFree (lowered lastText) = true := rfl
theorem lastCode_eq (pc : ℕ) : lastCode pc = code pc ++ extractCode (pc+75) :=
  fragment_seq ctl (lowered text) (lowered extractText) pc

theorem last_placement (before after : Program) :
    At (before ++ lastCode before.length ++ after) before.length (lastCode before.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem last_exact (ht : 0 < T) (lay : Layout W a b c d T X Y Z w) (fits : Fits J w)
    (h : Input J X Y Z g q o m) :
    let r := Split.prefer J.cost q ((J.search ht).candidate g o)
    ∃ u, ExactRun W lastText m u (ticks J ht g q o + extractTicks r) writes ∧
      Input J X Y Z g r o u ∧ Extracted J r u := by
  obtain ⟨v,step,res⟩ := exact_run ht lay fits h
  obtain ⟨u,path,post⟩ := extract_exact lay.room res.cache
  have both := (step.enlarge (footprint_sub ..)).seq (path.enlarge (by decide))
  exact ⟨u,both,h.keep lay.high both.frame post.cache,post⟩

theorem last_run (ht : 0 < T) (lay : Layout W a b c d T X Y Z w) (fits : Fits J w)
    (h : Input J X Y Z g q o m) :
    let r := Split.prefer J.cost q ((J.search ht).candidate g o)
    Runs W lastText m (ticks J ht g q o + extractTicks r) writes
      (fun u => Input J X Y Z g r o u ∧ Extracted J r u) := by
  obtain ⟨_,path,post⟩ := last_exact ht lay fits h
  exact path.runs post

theorem last_placed (ht : 0 < T) (lay : Layout W a b c d T X Y Z w) (fits : Fits J w)
    (h : Input J X Y Z g q o s.mem) (live : s.halted = false)
    (here : At H s.pc (lastCode s.pc)) (limit : s.pc+81 ≤ L) :
    let r := Split.prefer J.cost q ((J.search ht).candidate g o)
    let k := ticks J ht g q o + extractTicks r
    ∃ z, Return W L H s z 81 k writes ∧ PrefixIn lastText s.mem k writes ∧
      Input J X Y Z g r o z.mem ∧ Extracted J r z.mem := by
  obtain ⟨u,path,post⟩ := last_exact ht lay fits h
  obtain ⟨z,ret,eq⟩ := place path live here limit
  exact ⟨z,ret,path.writes,eq.symm ▸ post⟩

/-- Double abort followed immediately by physical fallback. No valid
descriptors or row pointers are required even to place this composition. -/
theorem empty_last (J : Split.IntInput a b c d) (room : 256 < W.hi)
    (empty : s.mem 141 = 0) (abort : s.mem 250 = 0) (live : s.halted = false)
    (here : At H s.pc (lastCode s.pc)) (limit : s.pc+81 ≤ L) :
    ∃ z, Return W L H s z 81 9 extractWrites ∧ Extracted J none z.mem ∧
      SameOutside extractWrites s.mem z.mem ∧ z.mem 145 = s.mem 145 := by
  have skip := abort_exact room abort
  have old : Cached J none (s.mem.update 256 1) := (skip.frame 141 (by decide)).trans empty
  obtain ⟨u,path,out⟩ := extract_exact room old
  have both := (skip.enlarge (F := extractWrites) (by decide)).seq path
  obtain ⟨z,ret,eq⟩ := place both live here limit
  have frame : SameOutside extractWrites s.mem z.mem := eq.symm ▸ both.frame
  exact ⟨z,ret,eq.symm ▸ out,frame,frame 145 (by decide)⟩

#print axioms lastText
#print axioms lastCode
#print axioms last_run
#print axioms last_placed
#print axioms empty_last

end CVPRelease.Incumbent
