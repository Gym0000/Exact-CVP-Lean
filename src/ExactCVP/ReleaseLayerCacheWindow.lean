import ExactCVP.ReleaseLayerCacheBridge

/-! # Installing the local weight cut for an earlier spine frame -/

namespace CVPRelease.LayerCache

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale cache Represents)
open Spec (Basis Coeff)
open RationalChart (projectOff)
open Edge (ExactRun)

variable {W : Window} {v u : Memory} {g F m n k w e : ℕ}
    {X : Data m n} {y : Column m} {D : ℤ} {A : Basis m n} {t : Fin m → ℚ}
variable {P : Program} {s z : State}
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {c j : ℕ} {xs : List (Coeff (n-k-j))} {Q : ℚ}

/-- Additional caller data for a nonterminal frame. The first cut can be
zero. The local cut j is distinct from the original offset k. The child
rows already lie below the incoming frontier. -/
structure WeightFrame (c F n k j : ℕ) (xs : List (Coeff (n-k-j))) (Q : ℚ)
    (u : Memory) : Prop where
  cut : j ≤ n-k
  high : 257 ≤ c
  stop : c + xs.length*(n-k-j) ≤ F
  index : u 171 = ↑j
  origin : u 172 = ↑c
  count : u 173 = ↑xs.length
  variance : (u 174 : ℚ) / u 175 = Q
  rows : Edge.TableAt u c xs.get

theorem Preserved.weight {stop : ℕ} (p : Preserved g F stop X y D k v u)
    (h : WeightFrame c F n k j xs Q v) : WeightFrame c F n k j xs Q u := by
  refine ⟨h.cut,h.high,h.stop,(p.low 171 (by decide) (by decide)).trans h.index,
    (p.low 172 (by decide) (by decide)).trans h.origin,
    (p.low 173 (by decide) (by decide)).trans h.count,?_,?_⟩
  · rw [p.low 174 (by decide) (by decide),p.low 175 (by decide) (by decide),h.variance]
  · intro a b
    have := Edge.flat_bound a b
    have lo := h.high
    have endc := h.stop
    exact (p.prior _ (by omega) (by omega)).trans (h.rows a b)

/-- Only descriptors move. In particular 245 receives the original rank
while 216 receives the current one and 217 receives the local cut. -/
def windowLinks : List Transfers.Link :=
  [(r[210],r[160]),(r[211],r[185]),(r[212],r[180]),(r[216],r[186]),(r[217],r[171]),(r[233],r[173]),
   (r[243],r[181]),(r[244],r[172]),(r[245],r[161]),(r[56],r[174]),(r[57],r[175])]

def windowProgram := transferProgram windowLinks

theorem window_valid : Transfers.valid windowLinks := by
  simp [Transfers.valid, windowLinks, Transfers.dest, Transfers.src]

theorem window_clean : coinFree (lowered (transferText windowLinks)) = true := rfl
theorem window_size : (lowered (transferText windowLinks)).size = 12 := rfl

/-- The window routine may start here. No child is invoked by this adapter. -/
structure WindowReady (c F : ℕ) (X : Data m n) (y : Column m) (D : ℤ)
    (k j : ℕ) (xs : List (Coeff (n-k-j))) (Q : ℚ) (u : Memory) : Prop where
  layout : WindowTable.Layout (source F m k) c (next F m n k) m (n-k) j xs.length
  input : WindowTable.Input (source F m k) c (next F m n k) (columns X y k) (rhs X y k)
    (scale X y D k) j xs n u
  variance : WindowTable.variance u = Q
  cut : j ≤ n-k
  cache : CacheRAM.Materialized (cacheBase F m n k) (current X y D k) u

theorem window_setup (l : Layout g F m n) (h : Input g F X y D k s.mem)
    (hk : k ≤ n) (out : Result F X y D k s.mem) (f : WeightFrame c F n k j xs Q s.mem)
    (live : s.halted = false) (here : At P s.pc (windowProgram s.pc)) :
    ∃ z, Transfer P s z windowLinks ∧ WindowReady c F X y D k j xs Q z.mem := by
  obtain ⟨z,mv⟩ := transfer_placed window_valid window_clean live here
  have keep := transfer_keep mv.paid.frame
  have hf := l.front
  have high : 257 < source F m k := by unfold source; omega
  obtain ⟨a,b,d,e,r⟩ := order F m n k
  have frame := out.ports
  have w := mv.loaded
  simp [Transfers.loaded, windowLinks, Transfers.dest, Transfers.src, Transfers.read] at w
  obtain ⟨dim,cur,base,rank,cut,count,den,origin,prec,num,dnm⟩ := w
  have stop := f.stop
  refine ⟨z,mv,⟨high,f.high,by rw [suffix_end F m hk]; omega,by omega⟩,
    ⟨⟨⟨dim.trans h.dim, cur.trans frame.cursor, base.trans frame.cols, rank.trans frame.rank, ?_⟩,
      cut.trans f.index⟩,den.trans frame.den,origin.trans f.origin,count.trans f.count,
      prec.trans h.rank,?_⟩,?_,f.cut,SpineRAM.cache_keep out.materialized ?_⟩
  · intro i hi r'
    exact (keep _ (by omega)).trans (out.views.packed i hi r')
  · intro i t'
    have := f.high
    exact (keep _ (by omega)).trans (f.rows i t')
  · rw [WindowTable.variance,num,dnm,f.variance]
  · intro i hi _
    exact keep _ (by omega)

/-- A composable certificate for the exact local cut and the original
precision rank. No positivity or nonemptiness is required to set up the arrays. -/
theorem WindowReady.cut_runs (h : WindowReady c F X y D k j xs Q u)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ n) :
    let a := next F m n k
    let U := columns X y k
    let v := rhs X y k
    let d := scale X y D k
    let B := WindowTable.rawBits u
    Runs (WindowTable.inputWindow a U v d j xs n u) WindowTable.text u
      (WindowTable.ticks m (n-k) j xs.length B) (WindowTable.writes a m (n-k) j xs.length)
      (WindowTable.Ready a U v d j xs Q n B) := by
  obtain ⟨p,li⟩ := suffix rep full hk
  rw [← h.variance]
  exact WindowTable.of_input h.layout h.input p li h.cut

/-- The spine's two offsets determine the two dependent ranks without a
strict progress premise. The setup starts in the reconstruction's exit. -/
theorem Execution.weight {b : State} {f : Spine.Frame n}
    {ys : List (Coeff (f.cols-f.cut))} (x : Execution P s b F X y D f.start)
    (l : Layout g F m n) (h : Input g F X y D f.start s.mem) (hk : f.start ≤ n)
    (frame : WeightFrame c F n f.start f.cut ys f.variance s.mem)
    (here : At P b.pc (windowProgram b.pc)) :
    ∃ z, Transfer P b z windowLinks ∧ WindowReady c F X y D f.start f.cut ys f.variance z.mem ∧
      run P (ticks m n f.start + 12) s = PMF.pure z := by
  have p := preserved l h (stop := next F m n f.start) (by rw [affine]; omega) x.paid.frame
  obtain ⟨z,mv,out⟩ := window_setup l p.input hk x.result (p.weight frame) x.paid.live here
  exact ⟨z,mv,out,by rw [x.paid.resume]; exact mv.paid.returned⟩

#print axioms transferText
#print axioms transferProgram
#print axioms windowLinks
#print axioms windowProgram
#print axioms window_valid
#print axioms window_setup
#print axioms WindowReady.cut_runs
#print axioms Execution.weight

end CVPRelease.LayerCache
