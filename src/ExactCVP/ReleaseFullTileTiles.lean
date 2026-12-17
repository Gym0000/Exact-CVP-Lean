import ExactCVP.ReleaseFullTilePads

/-! # Three consecutive signed squares, each using Edge.tileText -/
namespace CVPRelease.FullTile

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable RowAt)
open Split (IntTable)


def abPorts : Ports :=
  ⟨⟨111, by decide⟩,⟨120, by decide⟩,⟨103, by decide⟩,⟨122, by decide⟩,by decide⟩
def bcPorts : Ports :=
  ⟨⟨120, by decide⟩,⟨121, by decide⟩,⟨103, by decide⟩,⟨123, by decide⟩,by decide⟩
def caPorts : Ports :=
  ⟨⟨121, by decide⟩,⟨111, by decide⟩,⟨103, by decide⟩,⟨124, by decide⟩,by decide⟩

def tiles : Text := .seq (tileCall abPorts) (.seq (tileCall bcPorts) (tileCall caPorts))
def tilesTicks (T d : ℕ) := triple (5+Edge.tileTicks T d)

variable {a b c d T w : ℕ} {l : Locations} {m u : Memory}
  {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}


def tilesLog (h : ℕ) (J : Split.IntInput a b c d) (g : Split.BlockId a b c T) :
    Edge.Log :=
  let x := J.x ∘ Split.index J.ha g.1
  let y := J.y ∘ Split.index J.hb g.2.1
  let z := J.z ∘ Split.index J.hc g.2.2
  let s := src h T d
  tileCallLog h (h+T*d) s x y ++
    (tileCallLog (h+T*d) (h+T*d+T*d) (s+T*T) y z ++
      tileCallLog (h+T*d+T*d) h (s+T*T+T*T) z x)

theorem tilesLog_length (h : ℕ) (J : Split.IntInput a b c d) (g : Split.BlockId a b c T) :
    (tilesLog h J g).length = tilesTicks T d := by
  simp only [tilesLog,List.length_append,tileCallLog_length,tilesTicks,triple]

theorem tileLayouts (h : ℕ) {W : Window} (high : 258 ≤ h) (e : base h T d ≤ W.hi) :
    let y := h+T*d
    let z := y+T*d
    let s := src h T d
    Edge.TileLayout W h y s T d ∧ Edge.TileLayout W y z (s+T*T) T d ∧
      Edge.TileLayout W z h (s+T*T+T*T) T d := by
  dsimp only [src,triple]
  unfold base src triple at e
  refine ⟨Edge.TileLayout.ofApart ?_ ?_ ?_ ?_ ?_ ?_ (.inl ?_) (.inl ?_),
    Edge.TileLayout.ofApart ?_ ?_ ?_ ?_ ?_ ?_ (.inl ?_) (.inl ?_),
    Edge.TileLayout.ofApart ?_ ?_ ?_ ?_ ?_ ?_ (.inl ?_) (.inl ?_)⟩ <;> omega

theorem Bounds.clamped (hw : Bounds w J) (g : Split.BlockId a b c T) :
    FitsTable w (J.x ∘ Split.index J.ha g.1) ∧
    FitsTable w (J.y ∘ Split.index J.hb g.2.1) ∧
    FitsTable w (J.z ∘ Split.index J.hc g.2.2) :=
  ⟨fun i => hw.xs (Split.index J.ha g.1 i),fun i => hw.ys (Split.index J.hb g.2.1 i),
    fun i => hw.zs (Split.index J.hc g.2.2 i)⟩

theorem Bounds.signed (hw : Bounds w J) (g : Split.BlockId a b c T) :
    FitsTable (Edge.accWidth w d) (J.weights g).ab ∧
    FitsTable (Edge.accWidth w d) (J.weights g).bc ∧
    FitsTable (Edge.accWidth w d) (J.weights g).ca := by
  obtain ⟨x,y,z⟩ := hw.clamped g
  exact ⟨Edge.scores_fit x y,Edge.scores_fit y z,Edge.scores_fit z x⟩

/-- The orientation of the third call is Z followed by X. Every physical
argument change is charged even when two bases happen to coincide. -/
theorem tiles_exact (ht : 0 < T) (lay : Layout l a b c d) (wide : Bounds w J)
    (p : Prepared l J g m) (data : Padded l.pad J g m) :
    ∃ u, ExactRun (window a b c l.pad T d w) tiles m u (tilesTicks T d)
      (changes (src l.pad T d) (triple (T*T))) ∧
      BlockABI.SignedAt u (src l.pad T d) (J.weights g).ab (J.weights g).bc (J.weights g).ca ∧
      Edge.Observed tiles m (tilesLog l.pad J g) := by
  have hi := lay.high
  have hs : l.pad ≤ src l.pad T d := Nat.le_add_right ..
  obtain ⟨ab,bc,ca⟩ := tileLayouts _ hi (ceiling a b c l.pad T d w)
  obtain ⟨x,y,z⟩ := wide.clamped g
  have a0 := p.original.regs
  obtain ⟨s,first,A,aobs⟩ := tileCall_exact (r := abPorts) ab
    ⟨a0.scratch,p.ptrs.y,a0.stride,p.ptrs.ab⟩ p.ptrs.side data.xs data.ys x y ht le_rfl
  have v := p.keep lay hs first.frame
  have d1 := data.keep hi le_rfl first.frame
  obtain ⟨t,second,B,bobs⟩ := tileCall_exact (r := bcPorts) bc
    ⟨v.ptrs.y,v.ptrs.z,v.original.regs.stride,v.ptrs.bc⟩ v.ptrs.side d1.ys d1.zs y z ht le_rfl
  have u := v.keep lay (hs.trans (Nat.le_add_right ..)) second.frame
  have d2 := d1.keep hi (Nat.le_add_right ..) second.frame
  obtain ⟨f,third,C,cobs⟩ := tileCall_exact (r := caPorts) ca
    ⟨u.ptrs.z,u.original.regs.scratch,u.original.regs.stride,u.ptrs.ca⟩
    u.ptrs.side d2.zs d2.xs z x ht le_rfl
  have tail := join second third
  exact ⟨f,join first tail,⟨table_keep A (by omega) le_rfl tail.frame,
    table_keep B (by omega) le_rfl third.frame,C⟩,
    aobs.seq first (tileCallLog_length ..) (bobs.seq second (tileCallLog_length ..) cobs)⟩

#print axioms tiles
#print axioms Bounds.signed
#print axioms tiles_exact

end CVPRelease.FullTile
