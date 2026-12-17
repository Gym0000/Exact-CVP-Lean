import ExactCVP.ReleaseIncumbentSave

/-! # One epilogue at an arbitrary program address -/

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

/-- Only the compiler control cell can change on an abort. -/
theorem abort_exact (room : 256 < W.hi) (flag : m 250 = 0) :
    ExactRun W text m (m.update 256 1) 3 {256} := by
  have off : ¬0 < m 250 := by omega
  have wide : bits (m 250) ≤ (W.env 0).width := by rw [flag]; exact Nat.zero_le _
  exact nonpositive (r := r[250]) (skip_exact W {256} m) off room wide (by decide)

def footprint (J : Split.IntInput a b c d) (ht : 0 < T) (g : Split.BlockId a b c T)
    (q : Option (TripleIndex a b c)) : Option (Coord T) → Finset ℕ
  | none => {256}
  | some i => saveSet J q ((J.search ht).lift g i)

theorem footprint_sub (J : Split.IntInput a b c d) (ht : 0 < T) (g : Split.BlockId a b c T)
    (q : Option (TripleIndex a b c)) (o : Option (Coord T)) :
    footprint J ht g q o ⊆ writes := by
  cases o with
  | none => exact (show ({256} : Finset ℕ) ⊆ writes by decide)
  | some i => exact (save_bounds ..).2

/-- The occupied path uses the original rows, even when many local
coordinates map to the same last index. -/
theorem present_exact (ht : 0 < T) (i : Coord T)
    (lay : Layout W a b c d T X Y Z w) (fits : Fits J w)
    (h : Input J X Y Z g q (some i) m) :
    let r := (J.search ht).lift g i
    ∃ u, ExactRun W text m u (ticks J ht g q (some i)) (saveSet J q r) ∧
      Cached J (Split.prefer J.cost q (some r)) u := by
  intro r
  obtain ⟨u,clamp,lifted⟩ := lift_exact J ht i lay h.args h.result
  have fr := clamp.frame.mono scratch_sub
  obtain ⟨room,v,ptr,src⟩ := pointer_exact lay (h.args.keep fr) (h.rows.keep lay.high fr) lifted
  have dim := (ptr.frame 133 (by decide)).trans (h.args.keep fr).dim
  obtain ⟨z,scan,key,_⟩ := score_exact room src dim fits (Nat.le_of_succ_le lay.width)
  have scan' := scan.enlarge (F := work) (by decide)
  have both := ptr.frame.trans scan'.frame
  have old := (h.cache.keep clamp.frame).keep (both.mono work_sub)
  obtain ⟨y,save,res⟩ := save_exact lay fits (lifted.keep both) key old
  have sub := (save_bounds J q r).1
  have sub' := work_sub.trans sub
  have bodyPath := (clamp.enlarge sub).seq
    ((ptr.enlarge sub').seq ((scan'.enlarge sub').seq save))
  have flag : m 250 = 1 := h.result.1
  have on : 0 < m 250 := by omega
  have wide : bits (m 250) ≤ (W.env 0).width := by rw [flag]; exact Writer.word_one W
  exact ⟨y,positive (r := r[250]) (no := .skip) bodyPath on lay.room wide,res⟩

/-- An exact physical run, including a path-dependent prefix footprint. -/
theorem exact_run (ht : 0 < T) (lay : Layout W a b c d T X Y Z w) (fits : Fits J w)
    (h : Input J X Y Z g q o m) :
    ∃ u, ExactRun W text m u (ticks J ht g q o) (footprint J ht g q o) ∧
      Input J X Y Z g (Split.prefer J.cost q ((J.search ht).candidate g o)) o u := by
  cases o with
  | none =>
    have trace := abort_exact lay.room h.result
    have fr := trace.frame.mono (show ({256} : Finset ℕ) ⊆ scratch by decide)
    change ∃ u, ExactRun W text m u 3 {256} ∧ Input J X Y Z g (Split.prefer J.cost q none) none u
    rw [prefer_right]
    exact ⟨_,trace,h.keep lay.high (fr.mono scratch_sub) (h.cache.keep fr)⟩
  | some i =>
    obtain ⟨u,path,post⟩ := present_exact ht i lay fits h
    exact ⟨u,path,h.keep lay.high (path.frame.mono (save_bounds ..).2) post⟩

theorem update_run (ht : 0 < T) (lay : Layout W a b c d T X Y Z w) (fits : Fits J w)
    (h : Input J X Y Z g q o m) :
    Runs W text m (ticks J ht g q o) writes
      (Input J X Y Z g (Split.prefer J.cost q ((J.search ht).candidate g o)) o) := by
  obtain ⟨_,path,out⟩ := exact_run ht lay fits h
  exact (path.enlarge (footprint_sub ..)).runs out

/-- Explicit final PC and deterministic PMF, with charged time, local
operand bounds, and caller memory framed throughout execution. -/
structure Return (W : Window) (L : ℕ) (H : Program) (s t : State)
    (len k : ℕ) (E : Finset ℕ) : Prop where
  pc : t.pc = s.pc + len
  live : t.halted = false
  span : Span W L H s t k
  writes : WritePrefix H s k E
  frame : ∀ j ≤ k, ∀ v ∈ (run H j s).support, SameOutside E s.mem v.mem

theorem place {t0 : Text} {u : Memory} {k : ℕ} {E : Finset ℕ}
    (path : ExactRun W t0 s.mem u k E)
    (live : s.halted = false) (here : At H s.pc (fragment ctl (lowered t0) s.pc))
    (limit : s.pc + (lowered t0).size ≤ L) :
    ∃ z, Return W L H s z (lowered t0).size k E ∧ z.mem = u := by
  obtain ⟨z,pc,running,eq,span,_,pre,fr⟩ := path.placed (post := fun m => m = u)
    rfl H s rfl live here L limit
  exact ⟨z,⟨pc,running,span,pre,fr⟩,eq⟩

theorem update_placed (ht : 0 < T) (lay : Layout W a b c d T X Y Z w) (fits : Fits J w)
    (h : Input J X Y Z g q o s.mem) (live : s.halted = false)
    (here : At H s.pc (code s.pc)) (limit : s.pc+75 ≤ L) :
    let k := ticks J ht g q o
    let E := footprint J ht g q o
    ∃ z, Return W L H s z 75 k E ∧ PrefixIn text s.mem k E ∧
      SameOutside E s.mem z.mem ∧
      Input J X Y Z g (Split.prefer J.cost q ((J.search ht).candidate g o)) o z.mem ∧
      z.time ≤ s.time + W.unit L * (14*d + 45) := by
  obtain ⟨u,path,out⟩ := exact_run ht lay fits h
  obtain ⟨z,ret,eq⟩ := place path live here limit
  exact ⟨z,ret,path.writes,eq.symm ▸ path.frame,eq.symm ▸ out,
    ret.span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ticks_le ..)) _)⟩

theorem preserves (fr : SameOutside writes m u) :
    (∀ i, 100 ≤ i → i < 141 → u i = m i) ∧ (∀ i, 146 ≤ i → i < 256 → u i = m i) ∧
    u 210 = m 210 ∧ u 220 = m 220 ∧ (∀ i, 250 ≤ i → i ≤ 253 → u i = m i) ∧
    (∀ i, 256 < i → u i = m i) := by
  refine ⟨fun i _ _ => fr i ?_, fun i _ _ => fr i ?_, fr 210 ?_, fr 220 ?_,
    fun i _ _ => fr i ?_, fun i _ => fr i ?_⟩ <;> rw [mem_writes] <;> omega

#print axioms abort_exact
#print axioms exact_run
#print axioms update_run
#print axioms update_placed

end CVPRelease.Incumbent
