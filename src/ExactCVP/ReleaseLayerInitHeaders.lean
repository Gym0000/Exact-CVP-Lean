import ExactCVP.ReleaseLayerInitArithmetic

/-! # Taking the four arithmetic blocks from raw input to the loop head -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem

namespace CVPRelease.LayerInit
open EmitPairs (Trace)

structure Enough (W : Window) (a : Source) (c t : ℕ) : Prop where
  last : a.stop c t ≤ W.hi
  width : (2*a.N).size ≤ W.width

/-- The setup prices only its own operands, even when the retained
coefficient or path words are much wider. -/
def narrow (a : Source) (c t : ℕ) : Window :=
  ⟨258,a.stop c t,RouteKeysRAM.Table.bitCount (2*a.N),by decide⟩

theorem enough_narrow (a : Source) (c t : ℕ) : Enough (narrow a c t) a c t :=
  ⟨le_rfl,(RouteKeysRAM.Table.bitCount_eq _).ge⟩

theorem enough_full (a : Source) (c t : ℕ) : Enough (a.window c t) a c t := by
  refine ⟨le_rfl,?_⟩
  simp only [Source.window,LayerJoin.width_eq]
  exact (le_max_right ..).trans (le_max_right ..)

variable {W : Window} {m v s y z : Mem} {a : Source} {c t B : ℕ} {ops : Ops}

theorem Enough.base (e : Enough W a c t) : a.p+a.n+4*a.u ≤ W.hi := by
  have := e.last
  rw [Source.cells] at this
  omega

theorem Enough.room (e : Enough W a c t) (h : Valid a) : 256 < W.hi :=
  (h.room c t).trans_le e.last

theorem Enough.count (e : Enough W a c t) : a.u ≤ W.hi := by have := e.base; omega
theorem Enough.cap (e : Enough W a c t) : c ≤ W.hi :=
  (Nat.le_add_left ..).trans e.last

/-- The stage postcondition is indexed by the selected lengths, without
any assumption about the word at the first unused address. -/
structure Registers (a : Source) (c t : ℕ) (v : Mem) : Prop where
  shape : Shape a v
  bases : Bases a.p a.n a.u v
  cap : Capacity c t v
  outputs : Outputs (a.buffers c t).hits a.n c t v

theorem registers (sh : Shape a s) (bs : Bases a.p a.n a.u y) (ct : Capacity c t z)
    (out : Outputs (a.buffers c t).hits a.n c t v)
    (f : SameOutside baseRegs s y) (g : SameOutside capRegs y z) (r : SameOutside outRegs z v) :
    Registers a c t v := by
  have last := (g.mono (Finset.subset_union_left (s₂ := outRegs))).trans
    (r.mono Finset.subset_union_right)
  have all := (f.mono (Finset.subset_union_left (s₂ := capRegs ∪ outRegs))).trans
    (last.mono Finset.subset_union_right)
  exact ⟨⟨(all _ (by decide)).trans sh.zero,(all _ (by decide)).trans sh.one,
    (all _ (by decide)).trans sh.count,(all _ (by decide)).trans sh.stride,
    (all _ (by decide)).trans sh.tmp,(all _ (by decide)).trans sh.divisor⟩,
    ⟨(last _ (by decide)).trans bs.keys,(last _ (by decide)).trans bs.flags,
      (last _ (by decide)).trans bs.ids,(last _ (by decide)).trans bs.home,
      (last _ (by decide)).trans bs.hits⟩,
    ⟨(r _ (by decide)).trans ct.1,(r _ (by decide)).trans ct.2⟩,out⟩

/-- A contract for the small fragment that selects the capacity and
lane length. Both implementations below have exactly three instructions. -/
def Selects (W : Window) (a : Source) (c t : ℕ) (ops : Ops) (m : Mem) :=
  ∀ v : Mem, v 103 = (a.u : ℤ) → v 204 = m 204 → v 20 = 0 →
    Direct W (block ops) v 3 capRegs (Capacity c t)

theorem select_middle (h : Valid a) (e : Enough W a a.u (2*a.u)) :
    Selects W a a.u (2*a.u) middleOps m :=
  fun _ rows _ zero => middle_cap (e.room h) e.count rows zero

theorem select_root (h : Valid a) (e : Enough W a B (4*a.u)) (quota : m 204 = (B : ℤ)) :
    Selects W a B (4*a.u) rootOps m :=
  fun _ rows copy zero => root_cap (e.room h) e.count e.cap rows (copy.trans quota) zero

theorem headers_exact (h : Valid a) (input : Input a m) (e : Enough W a c t)
    (select : Selects W a c t ops m) :
    Direct W (headers ops) m 23 headerRegs (Registers a c t) := by
  have room := e.room h
  obtain ⟨s,x,sh⟩ := shape_exact room e.base e.width input
  have rows := (x.frame 103 (by decide)).trans input.rows
  obtain ⟨y,b,bs⟩ := base_exact room e.base sh.tmp sh.stride rows
  have left := (b.frame 204 (by decide)).trans (x.frame 204 (by decide))
  obtain ⟨z,l,ct⟩ := select y ((b.frame 103 (by decide)).trans rows) left
    ((b.frame 20 (by decide)).trans sh.zero)
  have hits : z 209 = ((a.buffers c t).hits : ℤ) :=
    (l.frame 209 (by decide)).trans bs.hits
  have stride := (l.frame 24 (by decide)).trans ((b.frame 24 (by decide)).trans sh.stride)
  obtain ⟨v,r,out⟩ := output_exact room (by have := e.base; omega : a.n ≤ W.hi)
    e.last hits stride ct
  have full := (x.enlarge (by decide : shapeRegs ⊆ headerRegs)).seq
    ((b.enlarge (by decide)).seq ((l.enlarge (by decide)).seq (r.enlarge (by decide))))
  exact ⟨v,full,registers sh bs ct out b.frame l.frame r.frame⟩

theorem Registers.after_fill (r : Registers a c t m) (h : Valid a)
    (input : Input a v) (fr : SameOutside (fillWrites a.ids a.u) m v)
    (words : WordsAt v a.ids (Radix.encode (List.finRange a.u))) :
    LayerJoin.Entry a.table (a.buffers c t) a.N (List.finRange a.u) v ∧
      v 115 = (a.stop c t : ℤ) := by
  have high := h.ids
  have reg (q : ℕ) (lo : 100 ≤ q) (hi : q < 256) : v q = m q :=
    fr _ (by simp only [fillWrites,Finset.mem_union,mem_loop,mem_rg]; omega)
  have sh := r.shape
  have bs := r.bases
  have out := r.outputs
  exact ⟨⟨⟨⟨input.dim,input.cols,input.level,input.rows,input.src,input.mat,input.paths,
    (reg _ (by decide) (by decide)).trans sh.tmp,(reg _ (by decide) (by decide)).trans bs.keys,
    (reg _ (by decide) (by decide)).trans bs.flags⟩,input.resident.coeff,input.resident.matrix,
    input.resident.paths⟩,⟨(reg _ (by decide) (by decide)).trans out.outX,
    (reg _ (by decide) (by decide)).trans out.outR,(reg _ (by decide) (by decide)).trans sh.divisor,
    (reg _ (by decide) (by decide)).trans bs.hits,(reg _ (by decide) (by decide)).trans out.temp⟩,
    ⟨(reg _ (by decide) (by decide)).trans bs.ids,(reg _ (by decide) (by decide)).trans bs.home,
      List.Perm.refl _,words⟩⟩,(reg _ (by decide) (by decide)).trans out.stop⟩

end CVPRelease.LayerInit
