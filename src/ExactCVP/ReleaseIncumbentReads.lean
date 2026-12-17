import ExactCVP.ReleaseIncumbentAccess

/-! # Exact signed load schedule and read-only high memory -/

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

open Edge (Observed Log loopLog)
open Chunks (Access Follows indirect blockLog)
variable {P Q R : ℕ}

def roundLog (J : Split.IntInput a b c d) (p : TripleIndex a b c) (P Q R : ℕ)
    (i : Fin d) : Log :=
  [none,none,none,none,
   some (.read (P+i.val) (J.x p.1 i)),some (.read (Q+i.val) (J.y p.2.1 i)),
   some (.read (R+i.val) (J.z p.2.2 i)),none,none,none,none]

def scoreLog (J : Split.IntInput a b c d) (p : TripleIndex a b c) (P Q R : ℕ) : Log :=
  [none,none,none] ++ loopLog (roundLog J p P Q R) d le_rfl

theorem scoreLog_length (J : Split.IntInput a b c d) (p : TripleIndex a b c) (P Q R : ℕ) :
    (scoreLog J p P Q R).length = scoreTicks d := by
  rw [scoreLog,List.length_append,Edge.loopLog_length (ticks := 11) (fun _ => rfl)]
  rfl

theorem round_accesses (i : Fin d) (room : Room W d P Q R)
    (h : Scan J p P Q R (i.val+1) m) :
    Observed body m (roundLog J p P Q R i) := by
  obtain ⟨_,_,ep,_,p1,p3,p4,p5⟩ := read_bounds i room.high.x room.pe
  obtain ⟨_,_,eq,_,q1,q3,q4,q5⟩ := read_bounds i room.high.y room.qe
  obtain ⟨_,_,er,_,r1,r3,r4,r5⟩ := read_bounds i room.high.z room.re
  have log : blockLog readOps m ++ [none,none,none,none] = roundLog J p P Q R i := by
    simp [readOps,blockLog,Named.Op.lower,Op.instruction,Op.eval,indirect,roundLog,
      Finsupp.update_apply,h.live.one,h.live.count,h.src.xp,h.src.yp,h.src.zp,
      ep,eq,er,p1,p3,p4,p5,q1,q3,q4,q5,r1,r3,r4,r5,h.src.x i,h.src.y i,h.src.z i]
  rw [← log]
  exact observe_head _ (by simp [readOps,Named.Op.lower])
    (Observed.ops _ (by simp [squareOps,Named.Op.lower]) rfl)

theorem score_accesses (room : Room W d P Q R) (src : Source J p P Q R m)
    (dim : m 133 = (d : ℤ)) (fits : Fits J w) (wide : keyWidth w d ≤ (W.env 0).width) :
    Observed scoreText m (scoreLog J p P Q R) := by
  obtain ⟨s,init,live⟩ := start_exact room dim
  have start : Scan J p P Q R d s :=
    ⟨src.keep room.high init.frame, by rw [suffix_start]; exact live⟩
  have first : Observed (block startOps) m [none,none,none] :=
    Observed.ops _ (by simp [startOps,Named.Op.lower]) rfl
  exact first.seq init rfl (Observed.countdown (reg := r[21]) (I := Scan J p P Q R)
    (f := roundLog J p P Q R) (ticks := 11) (fun _ => rfl)
    (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control room.high)
    (fun _ _ hj inv => inv.round hj room fits wide)
    (fun i _ inv => round_accesses i room inv) start)

def accessLog (J : Split.IntInput a b c d) (ht : 0 < T) (X Y Z : ℕ)
    (g : Split.BlockId a b c T) (q : Option (TripleIndex a b c)) : Option (Coord T) → Log
  | none => [none,none,none]
  | some i =>
    let p := (J.search ht).lift g i
    none :: (List.replicate 24 none ++ (List.replicate 6 none ++
      (scoreLog J p (X+p.1.val*d) (Y+p.2.1.val*d) (Z+p.2.2.val*d) ++
        List.replicate (saveTicks J.cost q p) none)))

theorem accessLog_length (J : Split.IntInput a b c d) (ht : 0 < T) (X Y Z : ℕ)
    (g : Split.BlockId a b c T) (q : Option (TripleIndex a b c)) (o : Option (Coord T)) :
    (accessLog J ht X Y Z g q o).length = ticks J ht g q o := by
  cases o with
  | none => rfl
  | some i =>
    simp only [accessLog,List.length_cons,List.length_append,List.length_replicate,
      scoreLog_length,ticks]
    omega

/-- At every tick the only possible indirect operations are precisely
the descending triples of signed loads, with actual addresses and values. -/
theorem update_accesses (ht : 0 < T) (lay : Layout W a b c d T X Y Z w) (fits : Fits J w)
    (h : Input J X Y Z g q o m) :
    Observed text m (accessLog J ht X Y Z g q o) := by
  cases o with
  | none =>
    have zero : m 250 = 0 := h.result
    have off : ¬0 < m 250 := by omega
    exact observe_off (r := r[250]) [] (by simp) off
  | some i =>
    have flag : m 250 = 1 := h.result.1
    have on : 0 < m 250 := by omega
    obtain ⟨u,clamp,lifted⟩ := lift_exact J ht i lay h.args h.result
    have fr := clamp.frame.mono scratch_sub
    obtain ⟨room,v,ptr,src⟩ := pointer_exact lay (h.args.keep fr) (h.rows.keep lay.high fr) lifted
    have dim := (ptr.frame 133 (by decide)).trans (h.args.keep fr).dim
    have wide := Nat.le_of_succ_le lay.width
    obtain ⟨z,scan,key,_⟩ := score_exact room src dim fits wide
    have old := ((h.cache.keep clamp.frame).keep (ptr.frame.mono work_sub)).keep
      (scan.frame.mono (show loopWrites ⊆ scratch by decide))
    have endLog := save_accesses key old
    have loads := (score_accesses room src dim fits wide).seq scan (scoreLog_length ..) endLog
    have ptrLog : Observed (block pointerOps) u (List.replicate 6 none) :=
      Observed.ops _ (by simp [pointerOps,Named.Op.lower]) rfl
    have first := lift_accesses J ht i lay h.args h.result
    exact observe_on (r := r[250]) on (first.seq clamp rfl (ptrLog.seq ptr rfl loads))

/-- The full log rules out a single indirect read even on a present
candidate whenever the input has zero coordinate dimension. -/
theorem no_load_zero {J : Split.IntInput a b c 0} (ht : 0 < T)
    (lay : Layout W a b c 0 T X Y Z w) (fits : Fits J w)
    (h : Input J X Y Z g q o m) (H : Program) (s : State)
    (hm : s.mem = m) (live : s.halted = false) (here : At H s.pc (code s.pc))
    (j : ℕ) (hj : j < ticks J ht g q o) (v : State) (hv : v ∈ (run H j s).support) :
    indirect v.mem H[v.pc]? = none := by
  have len := accessLog_length J ht X Y Z g q o
  have seen := update_accesses ht lay fits h H s hm live here j (len.symm ▸ hj) v hv
  rw [seen]
  have ok : ∀ x ∈ accessLog J ht X Y Z g q o, x = none := by
    cases o <;> simp [accessLog,scoreLog,loopLog]
  exact ok _ (List.getElem_mem _)

#print axioms accessLog
#print axioms update_accesses
#print axioms no_load_zero

end CVPRelease.Incumbent
