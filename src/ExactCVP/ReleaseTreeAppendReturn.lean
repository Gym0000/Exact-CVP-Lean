import ExactCVP.ReleaseTreeAppendTrace

/-! # The next caller state and the two physical readbacks -/

namespace CVPRelease.TreeAppend

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)
open TreeEdge (Args floorAddr)
open AppendRoots (cursor Controller)

variable {d r D c : ℕ} {J : Job d r D c} {a : Args} {P : Program} {s z : State}

variable {xs ys : List (Vec (15*d+r))} {left q : ℕ} {m : Memory}
    {x : Exit (List (Vec (15*d+r)))}

/-- All facts are about the memory after publication. The two tables
represent respectively the new roots and the entire accumulated sequence. -/
structure Ret (J : Job d r D c) (a : Args) (xs : List (Vec (15*d+r))) (left : ℕ)
    (s : State) (ys : List (Vec (15*d+r))) (z : State) : Prop where
  pc : z.pc = s.pc+1637
  live : z.halted = false
  next : Next J a z.mem
  saved : Sources J a z.mem
  bank : TreeEdge.Bank J a z.mem
  kept : Kept J a xs ys.length (z.mem 115).toNat s.mem z.mem
  controller : Controller a.acc left (xs++ys) z.mem
  fresh : WordsAt z.mem (cursor a.acc xs) (cw ys)
  capacity : ys.length ≤ a.B
  count : z.mem 212 = ys.length
  base : z.mem 110 = ((z.mem 110).toNat : ℤ)
  start : TreeEdge.peelBase J a ≤ (z.mem 110).toNat
  roots : Edge.TableAt z.mem (z.mem 110).toNat ys.get
  small : Edge.FitsTable J.W.width ys.get
  routes : z.mem 111 = (((z.mem 110).toNat + a.B*(15*d+r) : ℕ) : ℤ)
  free : z.mem 115 = (((z.mem 111).toNat + a.B : ℕ) : ℤ)
  lower : J.stop ≤ (z.mem 113).toNat
  upper : (z.mem 113).toNat ≤ J.dst + growth J a
  clean : Guest.Clean (z.mem 113).toNat z.mem
  time : z.time ≤ s.time + price J a ys.length

theorem Ret.read (h : Ret J a xs left s ys z) :
    PeelRAM.readback (15*d+r) z.mem = ys ∧ AppendRoots.readback (15*d+r) z.mem = xs++ys := by
  refine ⟨?_,h.controller.read⟩
  rw [PeelRAM.readback,h.count,Int.toNat_natCast]
  have tab : Edge.tableView z.mem (z.mem 110).toNat ys.length (15*d+r) = ys.get :=
    funext fun i => funext fun j => h.roots i j
  rw [tab,List.ofFn_get]

theorem Ret.loop (h : Ret J a xs left s ys z) :
    z.mem 100 = d ∧ z.mem 101 = r ∧ z.mem 102 = a.j ∧ z.mem 103 = J.k ∧
    z.mem 116 = a.B ∧ z.mem 117 = ((xs.length+ys.length : ℕ) : ℤ) ∧
    z.mem 118 = a.acc ∧ z.mem 119 = left ∧ (0 < z.mem 119 ↔ 0 < left) ∧
    z.mem 113 = z.mem 115 ∧ z.mem 113 = ((z.mem 113).toNat : ℤ) := by
  exact ⟨h.next.dim,h.next.cols,h.next.level,h.next.arrivals,h.next.cap,
    by rw [h.controller.stored,List.length_append],h.controller.ptr,h.controller.remaining,
    h.controller.branch.1,h.next.ptr,by rw [h.next.ptr]; exact h.saved.ptr⟩

theorem Ret.protect (h : Ret J a xs left s ys z) (lo : 140 ≤ q) (hi : q < 160) :
    z.mem q = s.mem q := h.kept.bank _ (by omega) (by omega) (by omega)

theorem Ret.cursor (h : Ret J a xs left s ys z) :
    (z.mem 118).toNat + (z.mem 117).toNat*(15*d+r) =
      AppendRoots.cursor a.acc xs + ys.length*(15*d+r) ∧
    (z.mem 113).toNat ≤ J.dst + (J.k+a.B+1)*cellRate (15*d+r) a.j := by
  refine ⟨?_,h.upper.trans (Nat.add_le_add_left (growth_le J a) _)⟩
  rw [h.controller.ptr,h.controller.stored,Int.toNat_natCast,Int.toNat_natCast]
  exact AppendRoots.cursor_append ..

theorem Suffix.low (h : Suffix J a xs left ys P s z) (hi : 104 ≤ q) (top : q < 256)
    (off : q ≠ 113 ∧ q ≠ 116 ∧ q ≠ 117 ∧ q ≠ 119) : z.mem q = s.mem q := by
  obtain ⟨w,copy,post⟩ := h.steps
  exact (post.move.frame _ (by rw [mem_publish]; omega)).trans
    (AppendRoots.bank (copy.incoming.high.trans_le (Nat.le_add_right ..)) copy.appended.frame
      top (by omega) off.2.2.1 off.2.2.2)

theorem Suffix.heap (h : Suffix J a xs left ys P s z)
    (hi : 256 < q) (lo : cursor a.acc xs + ys.length*(15*d+r) ≤ q) : z.mem q = s.mem q := by
  obtain ⟨w,copy,post⟩ := h.steps
  exact (post.heap hi).trans (AppendRoots.outside copy.appended.frame hi (.inr lo))

theorem Path.ret (path : Path J a xs left P s x) (b : J.Layout) (g : TreeEdge.Layout J a)
    (res : Reserve J a xs left s.mem) (clean : Guest.Clean J.stop s.mem)
    (pc : s.pc = J.pc) : Ret J a xs left s x.value x.state := by
  obtain ⟨cap,lo,hi⟩ := path.bounds b
  have kept := keep b res cap lo (TreeEdge.route_frame (path.route b g pc))
  have time := path.time b
  cases path with
  | @done v z y start p last =>
    have o := p.output (inner_layout b)
    have rootBase := last.low (q := 110) (by decide) (by decide) (by decide)
    have routes := last.low (q := 111) (by decide) (by decide) (by decide)
    have free := last.free
    have root : Edge.TableAt z.mem (z.mem 110).toNat y.value.output.get := by
      rw [rootBase]
      have start : J.stop ≤ (y.state.mem 110).toNat := by
        have h : TreeEdge.peelBase J a ≤ (y.state.mem 110).toNat := o.start
        unfold TreeEdge.peelBase TreeEdge.pathBase at h
        omega
      have low : cursor a.acc xs+y.value.output.length*(15*d+r) ≤ J.dst :=
        ((Nat.add_le_add_left (Nat.mul_le_mul_right _ o.length) _).trans res.room).trans
          (TreeEdge.floor_le b)
      have := b.high
      have stop : J.dst ≤ J.stop := Nat.le_add_right ..
      intro i j
      exact (last.heap (by omega) (by omega)).trans (o.dense i j)
    have count := last.low (q := 212) (by decide) (by decide) (by decide)
    obtain ⟨w,copy,post⟩ := last.steps
    have sources := restore_sources b start p copy
    have bank := start.input.bank
    have pres (i : ℕ) (l : 120 ≤ i) (u : i < 200) :=
      post.move.frame i (by rw [mem_publish]; omega)
    have eq (i : ℕ) (l : 120 ≤ i) (u : i < 200) :=
      (pres i l u).trans ((copy.bank l u).trans (edge_bank (inner_layout b) p l u))
    change J.stop ≤ (z.mem 115).toNat at lo
    change (z.mem 115).toNat ≤ TreeEdge.ceiling J a at hi
    change Ret J a xs left s y.value.output z
    refine ⟨?_,post.move.live,post.next,
      ⟨(pres _ (by decide) (by decide)).trans sources.dim,
        (pres _ (by decide) (by decide)).trans sources.cols,
        (pres _ (by decide) (by decide)).trans sources.level,
        (pres _ (by decide) (by decide)).trans sources.arrivals,
        (pres _ (by decide) (by decide)).trans sources.cap,
        by rw [post.free]; exact sources.ptr,hi⟩,
      ⟨(eq _ (by decide) (by decide)).trans bank.dim,
        (eq _ (by decide) (by decide)).trans bank.cols,
        (eq _ (by decide) (by decide)).trans bank.level,
        (eq _ (by decide) (by decide)).trans bank.matrix,
        (eq _ (by decide) (by decide)).trans bank.quota,
        (eq _ (by decide) (by decide)).trans bank.prior,
        (eq _ (by decide) (by decide)).trans bank.acc,
        (eq _ (by decide) (by decide)).trans bank.remaining⟩,
      kept,post.controller copy.appended.controller,?_,o.length,?_,
      by rw [rootBase]; exact o.base,by rw [rootBase]; exact o.start,root,o.small,
      by rw [routes,rootBase]; exact o.routes,by rw [free,routes]; exact o.free,
      by rw [post.next.ptr]; exact lo,by rw [post.next.ptr,← ceiling_eq]; exact hi,?_,time⟩
    · have mid : v.pc = (inner J).pc := start.move.next.trans (by rw [pc]; rfl)
      have atPC := (p.ret (inner_layout b) (inner_matrix g) start.input.raw mid).pc
      rw [post.move.next,copy.pc,atPC,start.move.next]
      rfl
    · intro i
      have high : 256 < cursor a.acc xs := res.high.trans_le (Nat.le_add_right ..)
      exact (post.heap (high.trans_le (Nat.le_add_right ..))).trans (copy.appended.fresh i)
    · exact count.trans o.count
    · rw [post.next.ptr]
      intro i h
      exact (kept.tail i h).trans (clean i (lo.trans h))

#print axioms Ret.read
#print axioms Ret.loop
#print axioms Ret.protect
#print axioms Ret.cursor
#print axioms Path.ret
end CVPRelease.TreeAppend
