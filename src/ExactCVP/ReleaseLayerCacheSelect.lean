import ExactCVP.ReleaseLayerCacheWindow

/-! # Projected score operands and a physical TabSelect entry -/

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

variable {B : TabSelect.Buffers} {xs : List (Coeff (n-k))} {b q : ℤ}

/-- The caller owns the raw table, workspace descriptors and tolerance.
Only the optional selection adapter requires these words. -/
structure SelectArgs (B : TabSelect.Buffers) (N : ℕ) (b q : ℤ) (u : Memory) : Prop where
  src : u 140 = ↑B.rows.source
  count : u 141 = ↑N
  keys : u 142 = ↑B.rows.keys
  marks : u 143 = ↑B.rows.marks
  rowIDs : u 144 = ↑B.rows.ids
  dense : u 145 = ↑B.rows.dest
  scores : u 146 = ↑B.scores
  ids : u 147 = ↑B.ids
  out : u 148 = ↑B.out
  num : u 149 = b
  den : u 150 = q

def selectLinks : List Transfers.Link :=
  [(r[210],r[140]),(r[211],r[141]),(r[212],r[186]),(r[214],r[142]),
   (r[215],r[143]),(r[216],r[144]),(r[217],r[145]),(r[230],r[160]),
   (r[231],r[182]),(r[232],r[183]),(r[233],r[146]),(r[234],r[147]),
   (r[235],r[148]),(r[236],r[161]),(r[237],r[181]),(r[238],r[149]),(r[239],r[150])]

def selectProgram := transferProgram selectLinks

theorem select_valid : Transfers.valid selectLinks := by
  simp [Transfers.valid, selectLinks, Transfers.dest, Transfers.src]

theorem select_clean : coinFree (lowered (transferText selectLinks)) = true := rfl
theorem select_size : (lowered (transferText selectLinks)).size = 18 := rfl

theorem Result.scores (out : Result F X y D k u) (rep : Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hk : k ≤ n) (b : ℤ) (hq : 0 < q) :
    TabSelect.Represents ⟨n,u 181,b,q⟩ (projected X y k) (rhs X y k)
      (Projector.image A k) (projectOff A k t) ((b : ℚ)/q) ∧
    Edge.TableAt u (u 182).toNat (projected X y k) ∧ Edge.RowAt u (u 183).toNat (rhs X y k) := by
  rw [out.ports.den,out.ports.mat,out.ports.vec,Int.toNat_natCast,Int.toNat_natCast]
  exact ⟨TabSelect.of_cut rep full hk n b q hq,out.views.mat,out.views.vec⟩

/-- This stops before the selector. No size, uniqueness or workspace
separation hypothesis is used to transfer the descriptors. -/
theorem select_setup (l : Layout g F m n) (h : Input g F X y D k s.mem)
    (out : Result F X y D k s.mem) (args : SelectArgs B xs.length b q s.mem)
    (mat : B.matrix = matrix F m n) (vec : B.target = target F m n k)
    (hi : 257 ≤ B.rows.source) (rows : Edge.TableAt s.mem B.rows.source xs.get)
    (live : s.halted = false) (here : At P s.pc (selectProgram s.pc)) :
    ∃ z, Transfer P s z selectLinks ∧
      TabSelect.Input B ⟨n,scale X y D k,b,q⟩ (projected X y k) (rhs X y k) xs z.mem ∧
      CacheRAM.Materialized (cacheBase F m n k) (current X y D k) z.mem := by
  obtain ⟨z,mv⟩ := transfer_placed select_valid select_clean live here
  have keep := transfer_keep mv.paid.frame
  have hf := l.front
  obtain ⟨a,c,d,e,_⟩ := order F m n k
  have p := out.ports
  have w := mv.loaded
  simp [Transfers.loaded, selectLinks, Transfers.dest, Transfers.src, Transfers.read] at w
  obtain ⟨src,N,stride,keys,marks,rowIDs,dense,dim,mt,vt,scores,ids,dst,rank,den,num,div⟩ := w
  refine ⟨z,mv,⟨⟨⟨dim.trans h.dim,?_,?_,scores.trans args.scores,ids.trans args.ids,
    dst.trans args.out,rank.trans h.rank,den.trans p.den,num.trans args.num,div.trans args.den⟩,
    src.trans args.src,N.trans args.count,stride.trans p.rank,keys.trans args.keys,
    marks.trans args.marks,rowIDs.trans args.rowIDs,dense.trans args.dense⟩,?_,?_,?_⟩,
    SpineRAM.cache_keep out.materialized ?_⟩
  · rw [mat]; exact mt.trans p.mat
  · rw [vec]; exact vt.trans p.vec
  · rw [mat]
    exact fun i j => (keep _ (by omega)).trans (out.views.mat i j)
  · rw [vec]
    exact fun i => (keep _ (by omega)).trans (out.views.vec i)
  · exact fun i j => (keep _ (by omega)).trans (rows i j)
  · intro i lo _
    exact keep _ (by omega)

theorem Preserved.select {N stop : ℕ} (p : Preserved g F stop X y D k v u)
    (h : SelectArgs B N b q v) : SelectArgs B N b q u := by
  obtain ⟨src,count,keys,marks,rowIDs,dense,scores,ids,out,num,den⟩ := h
  constructor <;> rw [p.low _ (by decide) (by decide)] <;> assumption

theorem Execution.select {r : State} (x : Execution P s r F X y D k)
    (l : Layout g F m n) (h : Input g F X y D k s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ n)
    (args : SelectArgs B xs.length b q s.mem) (hq : 0 < q)
    (mat : B.matrix = matrix F m n) (vec : B.target = target F m n k)
    (hi : 257 ≤ B.rows.source) (stop : B.rows.source + xs.length*(n-k) ≤ F)
    (rows : Edge.TableAt s.mem B.rows.source xs.get) (here : At P r.pc (selectProgram r.pc)) :
    let c : TabSelect.Scalars := ⟨n,scale X y D k,b,q⟩
    ∃ z, Transfer P r z selectLinks ∧ run P (ticks m n k + 18) s = PMF.pure z ∧
      TabSelect.Input B c (projected X y k) (rhs X y k) xs z.mem ∧
      TabSelect.Represents c (projected X y k) (rhs X y k)
        (Projector.image A k) (projectOff A k t) ((b : ℚ)/q) ∧
      CacheRAM.Materialized (cacheBase F m n k) (current X y D k) z.mem := by
  have p := preserved l h (stop := next F m n k) (by rw [affine]; omega) x.paid.frame
  have old : Edge.TableAt r.mem B.rows.source xs.get := by
    intro i j
    have := Edge.flat_bound i j
    exact (p.prior _ (by omega) (by omega)).trans (rows i j)
  obtain ⟨z,mv,input,res⟩ := select_setup l p.input x.result (p.select args) mat vec hi old
    x.paid.live here
  exact ⟨z,mv,by rw [x.paid.resume]; exact mv.paid.returned,input,TabSelect.of_cut rep full hk n b q hq,res⟩

#print axioms selectProgram
#print axioms select_valid
#print axioms Result.scores
#print axioms select_setup
#print axioms Execution.select

end CVPRelease.LayerCache
