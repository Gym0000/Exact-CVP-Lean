import ExactCVP.ReleaseLayerJoinScan

/-! # From an actual hit buffer to the two output arrays -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem

namespace CVPRelease.LayerJoin
open RouteKeysRAM (Table)
open Chronology (Hit)
open Edge (ExactRun)

variable {W : Window} {a : Table} {p : Buffers} {N c t k : ℕ} {m v y : Mem}
  {hs : List (Hit a.u)} {b : Text}

abbrev Emitted (a : Table) (p : Buffers) (N : ℕ) (hs : List (Hit a.u)) :=
  EmitPairs.Result (p.emit a) a.X a.R hs (2*N) a.coeffBits a.pathBits

/-- The exact boundary memory y is both the adapter return and the
emitter entry. Its triple buffer comes from the producer at m. -/
structure Finish (W : Window) (a : Table) (p : Buffers) (N : ℕ) (hs : List (Hit a.u))
    (b : Text) (k : ℕ) (m y v : Mem) : Prop where
  moves : ExactRun W b m y k argRegs
  ready : EmitPairs.Input (p.emit a) a.X a.R hs (2*N) y
  trace : EmitPairs.Trace W EmitPairs.emitPairs y v (EmitPairs.ticks a.n hs.length)
    (EmitPairs.writes (p.emit a) a.n hs.length) (EmitPairs.schedule (p.emit a) a.X a.R hs (2*N))
  result : Emitted a p N hs v

theorem Finish.exact (f : Finish W a p N hs b k m y v) :
    ExactRun W (.seq b EmitPairs.emitPairs) m v (k + EmitPairs.ticks a.n hs.length)
      (afterWrites a p hs.length) :=
  (f.moves.enlarge Finset.subset_union_left).seq
    (f.trace.toExactRun.enlarge Finset.subset_union_right)

/-- Construct the emitter entry on the physical adapter path, with no
assumption on unread words of either output region. -/
theorem finish (l : Space W a p N c t) (hc : hs.length ≤ c)
    (input : RouteKeysRAM.Input a m) (triples : WordsAt m p.hits (Middle.words hs))
    (moves : Slots.Exact W b m k argRegs (EmitPairs.Args (p.emit a) a.u a.n hs.length (2*N))) :
    ∃ y v, Finish W a p N hs b k m y v := by
  obtain ⟨y,path,args,frame,pre⟩ := moves
  have resident := ((args_free l.keys).keep frame).input input
  have atY : WordsAt y p.hits (Middle.words hs) := by
    apply wordsAt_frame triples frame
    have hi : 256 < p.hits := l.emit.hitsHigh
    apply Finset.disjoint_left.mpr
    simp only [argRegs,mem_rg]
    omega
  have ready : EmitPairs.Input (p.emit a) a.X a.R hs (2*N) y :=
    ⟨args,resident.coeff,resident.pathsAt,atY⟩
  obtain ⟨v,trace,result⟩ := EmitPairs.emitPairs_exact (l.restrict hc) ready
    (Nat.mul_pos (by decide) l.positive) ⟨a.fits_coeff,a.path_bound⟩ l.payload
  exact ⟨y,v,⟨path,frame,pre⟩,ready,trace,result⟩

/-- Logical row order at the input, indexed by the original occurrence ID. -/
def rows (a : Table) : Fin a.u → Peel.Row a.n := fun i => (a.R i,a.X i)

noncomputable def next (a : Table) (N : ℕ) :=
  Peel.step a.M (Shear.order a.d a.m) (rows a) N a.j

noncomputable def last (a : Table) (B : ℕ) :=
  Peel.last a.M (Shear.order a.d a.m) (rows a) B

theorem next_eq (a : Table) (N : ℕ) :
    next a N = (hits a).map (fun h => (EmitPairs.route a.R (2*N) h,EmitPairs.pair a.X h)) := rfl

theorem last_eq (a : Table) (B : ℕ) (level : a.j = 0) :
    last a B = (topHits a B).map (EmitPairs.pair a.X) := by
  have idx : Peel.index a.M (Shear.order a.d a.m) (rows a) 0 = Middle.byHome a.key := by
    rw [← level]
    rfl
  rw [last,Peel.last,idx]
  rfl

/-- Physical observation of a list of packed rows. Register 212 is its
length, including in dimension zero where the coordinate array is empty. -/
structure Stored {n : ℕ} (p : Buffers) (ys : List (Peel.Row n)) (v : Mem) : Prop where
  length : v 212 = (ys.length : ℤ)
  coeff : WordsAt v p.newX (cw (ys.map Prod.snd))
  paths : WordsAt v p.newR (ys.map fun r => (r.1 : ℤ))

theorem stored (e : Emitted a p N hs v) :
    Stored p (hs.map (fun h => (EmitPairs.route a.R (2*N) h, EmitPairs.pair a.X h))) v := by
  constructor
  · rw [List.length_map]
    exact e.input.args.count
  · rw [List.map_map]
    exact e.words.1
  · rw [List.map_map]
    exact e.words.2

/-- Each observed output uses the original signed row cells and the
trigger's original path. All three IDs remain readable on return. -/
theorem read (e : Emitted a p N hs v) (input : RouteKeysRAM.Input a m)
    (i : Fin hs.length) :
    let h := hs.get i
    Middle.Triple v (p.hits+3*i.val) h ∧
    (∀ j : Fin a.n, v (p.newX+i.val*a.n+j.val) =
      (m (a.src+h.2.1.val*a.n+j.val) + m (a.src+h.2.2.val*a.n+j.val)) / 2) ∧
    v (p.newR+i.val) = m (a.paths+h.1.val) / ((2*N : ℕ) : ℤ) := by
  intro h
  refine ⟨e.input.read i,?_,?_⟩
  · intro j
    rw [input.coeff h.2.1 j,input.coeff h.2.2 j]
    exact (e.read i).1 j
  · rw [input.pathsAt h.1,← Int.natCast_ediv]
    exact (e.read i).2

theorem emit_mono {h : ℕ} (n : ℕ) (hc : h ≤ c) : EmitPairs.ticks n h ≤ EmitPairs.ticks n c := by
  rw [(EmitPairs.rate ..).1,(EmitPairs.rate ..).1]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _

end CVPRelease.LayerJoin
