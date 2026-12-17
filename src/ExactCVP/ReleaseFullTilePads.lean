import ExactCVP.ReleaseFullTileSetup

/-! # Three strided copies in one memory -/
namespace CVPRelease.FullTile

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable RowAt)
open Split (IntTable)


def xPorts : Ports := ⟨⟨108, by decide⟩,⟨111, by decide⟩,⟨100, by decide⟩,⟨105, by decide⟩,by decide⟩
def yPorts : Ports := ⟨⟨109, by decide⟩,⟨120, by decide⟩,⟨101, by decide⟩,⟨106, by decide⟩,by decide⟩
def zPorts : Ports := ⟨⟨110, by decide⟩,⟨121, by decide⟩,⟨102, by decide⟩,⟨107, by decide⟩,by decide⟩

def pads : Text := .seq (padCall xPorts) (.seq (padCall yPorts) (padCall zPorts))
def padsTicks (T d : ℕ) := triple (5+padTicks T d)

variable {a b c d T w : ℕ} {l : Locations} {m u : Memory}
  {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}


def padsLog (l : Locations) (J : Split.IntInput a b c d) (g : Split.BlockId a b c T) :
    Edge.Log :=
  padCallLog l.x l.pad J.ha J.x g.1 ++
    (padCallLog l.y (l.pad+T*d) J.hb J.y g.2.1 ++
      padCallLog l.z (l.pad+T*d+T*d) J.hc J.z g.2.2)

theorem padsLog_length (l : Locations) (J : Split.IntInput a b c d) (g : Split.BlockId a b c T) :
    (padsLog l J g).length = padsTicks T d := by
  simp only [padsLog,List.length_append,padCallLog_length,padsTicks,triple]

structure Padded (h : ℕ) (J : Split.IntInput a b c d) (g : Split.BlockId a b c T)
    (m : Memory) : Prop where
  xs : TableAt m h (J.x ∘ Split.index J.ha g.1)
  ys : TableAt m (h+T*d) (J.y ∘ Split.index J.hb g.2.1)
  zs : TableAt m (h+T*d+T*d) (J.z ∘ Split.index J.hc g.2.2)

structure Prepared (l : Locations) (J : Split.IntInput a b c d) (g : Split.BlockId a b c T)
    (m : Memory) : Prop where
  original : Original l J g m
  ptrs : Pointers l.pad T d m

theorem Prepared.keep {q n : ℕ} (p : Prepared l J g m) (lay : Layout l a b c d)
    (hq : l.pad ≤ q) (fr : SameOutside (changes q n) m u) : Prepared l J g u := by
  have := lay.high
  refine ⟨p.original.keep lay ?_ ?_,p.ptrs.keep (by omega) fr⟩ <;>
    intro i hi lo <;> exact fr i (by rw [mem_changes]; omega)

theorem Padded.keep {h q n : ℕ} (p : Padded h J g m) (high : 258 ≤ h)
    (hq : src h T d ≤ q) (fr : SameOutside (changes q n) m u) : Padded h J g u := by
  unfold src triple at hq
  exact ⟨table_keep p.xs (by omega) (by omega) fr,table_keep p.ys (by omega) (by omega) fr,
    table_keep p.zs (by omega) (by omega) fr⟩

theorem pads_exact (ht : 0 < T) (lay : Layout l a b c d) (wide : Bounds w J)
    (p : Prepared l J g m) :
    ∃ u, ExactRun (window a b c l.pad T d w) pads m u (padsTicks T d)
      (changes l.pad (triple (T*d))) ∧ Padded l.pad J g u ∧
      Edge.Observed pads m (padsLog l J g) := by
  let W := window a b c l.pad T d w
  have top := ceiling a b c l.pad T d w
  have side := (side_le l.pad T d).trans top
  have sizes : a ≤ W.hi ∧ b ≤ W.hi ∧ c ≤ W.hi := by simp only [W,window]; omega
  have hi := lay.high
  have endZ : l.pad+T*d+T*d+T*d ≤ W.hi := by
    unfold base src triple at top
    change _ ≤ (window a b c l.pad T d w).hi
    omega
  have x : Space W l.x l.pad a T d := ⟨lay.hx,lay.ex,by omega,sizes.1,side⟩
  have y : Space W l.y (l.pad+T*d) b T d :=
    ⟨lay.hy,lay.ey.trans (Nat.le_add_right ..),by omega,sizes.2.1,side⟩
  have z : Space W l.z (l.pad+T*d+T*d) c T d :=
    ⟨lay.hz,lay.ez.trans (by omega),endZ,sizes.2.2,side⟩
  have fits := wide.widen l.pad T
  have a0 := p.original.regs
  obtain ⟨s,xrun,xs,xobs⟩ := padCall_exact (r := xPorts) (i := g.1) J.ha ht x
    ⟨a0.x,a0.scratch,a0.lenX,a0.gx⟩ p.ptrs.side p.ptrs.stride p.original.xs fits.xs
  have v := p.keep lay le_rfl xrun.frame
  have a1 := v.original.regs
  obtain ⟨t,yrun,ys,yobs⟩ := padCall_exact (r := yPorts) (i := g.2.1) J.hb ht y
    ⟨a1.y,v.ptrs.y,a1.lenY,a1.gy⟩ v.ptrs.side v.ptrs.stride v.original.ys fits.ys
  have u := v.keep lay (Nat.le_add_right ..) yrun.frame
  have a2 := u.original.regs
  obtain ⟨f,zrun,zs,zobs⟩ := padCall_exact (r := zPorts) (i := g.2.2) J.hc ht z
    ⟨a2.z,u.ptrs.z,a2.lenZ,a2.gz⟩ u.ptrs.side u.ptrs.stride u.original.zs fits.zs
  have tail := join yrun zrun
  exact ⟨f,join xrun tail,⟨table_keep xs (by omega) le_rfl tail.frame,
    table_keep ys (by omega) le_rfl zrun.frame,zs⟩,
    xobs.seq xrun (padCallLog_length ..) (yobs.seq yrun (padCallLog_length ..) zobs)⟩

#print axioms pads
#print axioms pads_exact

end CVPRelease.FullTile
