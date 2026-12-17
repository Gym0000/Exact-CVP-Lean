import ExactCVP.ReleaseLayerJoinRoot

/-! # Fixed code sizes and the common operand envelope -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image

namespace CVPRelease.LayerJoin
open RouteKeysRAM (Table)

theorem producer_size : (lowered RouteKeysRAM.withMiddle).size = 371 := rfl
theorem rootProducer_size : (lowered RouteKeysRAM.withRoot).size = 378 := rfl
theorem middle_size : (lowered middle).size = 430 := rfl
theorem root_size : (lowered root).size = 438 := rfl

theorem middle_length (pc : ℕ) : (middleCode pc).length = 430 := by
  rw [middleCode,LinftySVP.Algorithm.Structured.fragment_length,middle_size]

theorem root_length (pc : ℕ) : (rootCode pc).length = 438 := by
  rw [rootCode,LinftySVP.Algorithm.Structured.fragment_length,root_size]

/-- The extra payload beyond the table builder is only the unsigned ID
width for radix scatter and the size of the packed-route divisor. -/
def width (a : Table) (N : ℕ) :=
  max a.width (max (Table.bitCount a.u) (Table.bitCount (2*N)))

theorem width_eq (a : Table) (N : ℕ) :
    width a N = max a.width (max a.u.size (2*N).size) := by
  rw [width,Table.bitCount_eq,Table.bitCount_eq]

def tight (W : Window) (a : Table) (N : ℕ) : Window := { W with width := width a N }

variable {W : Window} {a : Table} {p : Buffers} {N B c t k L : ℕ}
  {b : Text} {m v : Mem} {P : Image} {s z : CPU} {E : Finset ℕ}

theorem Space.wide (l : Space W a p N c t) : width a N ≤ W.width := by
  rw [width_eq]
  exact max_le l.keys.wide (max_le l.idsFit l.divFit)

theorem Space.tighten (l : Space W a p N c t) : Space (tight W a N) a p N c t := by
  have bounds : a.width ≤ width a N ∧ a.u.size ≤ width a N ∧ (2*N).size ≤ width a N := by
    rw [width_eq]
    omega
  have x := l.keys
  have y := l.emit
  exact ⟨⟨x.srcHigh,x.matHigh,x.pathsHigh,x.tmpHigh,x.keysHigh,x.flagsHigh,
    x.srcEnd,x.matEnd,x.pathsEnd,x.tmpEnd,x.keysEnd,x.flagsEnd,x.separate,
    x.tmpKeys,x.tmpFlags,x.outputs,bounds.1⟩,l.idTmp,bounds.2.1,bounds.2.2,l.positive,
    ⟨y.xHigh,y.rHigh,y.hitsHigh,y.outXHigh,y.outRHigh,y.xEnd,y.rEnd,y.hitsEnd,
      y.outXEnd,y.outREnd,y.separate,y.dest⟩,l.apartInput⟩

theorem MiddleSpace.tighten (l : MiddleSpace W a p N) : MiddleSpace (tight W a N) a p N := by
  have s := l.scan
  exact ⟨l.toSpace.tighten,⟨⟨s.homeHigh,s.flagsHigh,s.outHigh,s.tmpHigh,s.homeEnd,s.flagsEnd,
    s.outEnd,s.tmpEnd,s.sources,s.homeOut,s.flagsOut,s.homeTmp,s.flagsTmp,s.regions⟩,
    s.keyHigh,s.idHigh,s.keyEnd,s.idEnd,s.keyId,s.keyHome,s.idHome,s.keyFlags,s.idFlags,
    s.keyTmp,s.idTmp,s.keyOut,s.idOut⟩⟩

theorem RootSpace.tighten (l : RootSpace W a p N B) : RootSpace (tight W a N) a p N B := by
  have s := l.scan
  exact ⟨l.toSpace.tighten,⟨⟨s.homeHigh,s.flagsHigh,s.outHigh,s.tmpHigh,s.homeEnd,s.flagsEnd,
    s.outEnd,s.tmpEnd,s.sources,s.homeOut,s.flagsOut,s.homeTmp,s.flagsTmp,s.regions⟩,
    s.keyHigh,s.idHigh,s.keyEnd,s.idEnd,s.keyId,s.keyHome,s.idHome,s.keyFlags,s.idFlags,
    s.keyTmp,s.idTmp,s.keyOut,s.idOut⟩⟩

theorem expand_span (wide : width a N ≤ W.width) (path : Span (tight W a N) L P s z k) :
    Span W L P s z k := by
  have le : ((tight W a N).env L).width ≤ (W.env L).width :=
    Nat.add_le_add_right (Nat.add_le_add_right wide _) _
  have priceLe : (tight W a N).unit L ≤ W.unit L := by
    unfold Window.unit price
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.succ_le_succ le) _) _
  exact ⟨path.run,path.prefix.mono le_rfl le,
    path.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ priceLe) _)⟩

/-- Enlarge the allowance without choosing another machine path or clock. -/
theorem expand_run (wide : width a N ≤ W.width)
    (r : Edge.ExactRun (tight W a N) b m v k E) : Edge.ExactRun W b m v k E := by
  refine ⟨?_,r.frame,r.writes⟩
  intro s mem
  obtain ⟨z,out,pc,on,all⟩ := r.steps s mem
  exact ⟨z,out,pc,on,fun P live placed L limit => expand_span wide (all P live placed L limit)⟩

end CVPRelease.LayerJoin
