import ExactCVP.ReleaseAppendRootsWalk

/-! # At each guard the output is the flattening of the consumed prefix -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.AppendRoots
open CVP.IntegerAveraging
open LayerInit (Source Valid)
open EmitPairs (Trace forward)
open Edge (Log ExactRun loopLog)
open Chunks (Access blockLog indirect)

namespace Forest

open PeelRAM (answer firstFree)

variable {n base floor k j : ℕ} {s z y : CPU} {P : Image}
  {xs : List (Vec n)} {ts pre post : List (Tree n)}

/-- Cut at a physical guard, even if every preceding list was empty. -/
theorem History.split (r : History P base xs (pre++post) s z k)
    (ready : Ready base xs (pre++post) s.mem) :
    ∃ y f l, k = f+l ∧ execute P f s = PMF.pure y ∧ y.pc = s.pc ∧
      Ready base (xs++roots pre) post y.mem ∧ History P base (xs++roots pre) post y z l := by
  induction pre generalizing xs s k with
  | nil =>
    rw [show roots ([] : List (Tree n)) = [] from rfl,List.append_nil]
    exact ⟨s,0,k,(Nat.zero_add _).symm,rfl,rfl,ready,r⟩
  | cons t pre ih =>
    cases r with
    | more head tail =>
      obtain ⟨y,f,l,len,go,pc,ready',path⟩ := ih tail head.next
      rw [roots_cons,← List.append_assoc]
      exact ⟨y,_,l,by rw [len,← Nat.add_assoc],LayerJoin.follow head.run go,pc.trans head.pc,
        ready',path⟩

/-- The state reached after a prefix carries both the 117/118 readback
and the exact remaining countdown, at the original physical branch. -/
theorem Execution.guard (r : Execution P base xs ts s z k) (ready : Ready base xs ts s.mem)
    (split : ts = pre++post) :
    ∃ y f, f ≤ k ∧ execute P f s = PMF.pure y ∧ y.pc = s.pc ∧
      Ready base (xs++(pre.map Tree.roots).flatten) post y.mem ∧
      readback n y.mem = xs++(pre.map Tree.roots).flatten ∧
      y.mem 119 = (post.length : ℤ) ∧ History P base (xs++roots pre) post y z (k-f) := by
  subst ts
  obtain ⟨y,f,l,len,go,pc,next,path⟩ := r.history.split ready
  exact ⟨y,f,by omega,go,pc,next,next.controller.read,next.controller.remaining,
    by rw [len,Nat.add_sub_cancel_left]; exact path⟩

/-- Unpack a dependent visit at its own source dimension. -/
def Called {d : ℕ} (P : Image) (base left : ℕ) (s : CPU) (k : ℕ) :
    (t : Tree d) → List (Vec d) → Prop
  | .mk a B, xs =>
    ∃ y w v l, execute P 25 s = PMF.pure y ∧ y.pc = s.pc+27 ∧ w.pc = s.pc+971 ∧
      PeelRAM.Entry a B y.mem ∧ Controller base (left+1) xs y.mem ∧
      Linked P a B base left xs y w v l ∧ 25+l+ticks (words a B)+2 ≤ k ∧
      execute P (25+l+ticks (words a B)) s = PMF.pure v

theorem Visit.called {t : Tree n} {left : ℕ} (h : Visit P base t xs left s y j)
    (le : 1+j+2 ≤ k) : Called P base left s k t xs := by
  cases h with
  | mk test prep site entry before linked jump mem =>
    have start := LayerJoin.follow test prep
    have atCopy := linked.peel.returned.pc
    rw [site,Nat.add_assoc,PeelRAM.program_size] at atCopy
    rw [Called]
    refine ⟨_,_,_,_,start,site,atCopy,entry,before,linked,by omega,?_⟩
    rw [Nat.add_assoc]
    exact LayerJoin.follow start linked.returned.span.run

/-- A positive guard always leads to one genuine peel and its linked
collector at the same two absolute PCs. -/
theorem History.call {a : Source} {B : ℕ} {xs : List (Vec a.n)} {ts : List (Tree a.n)}
    (h : History P base xs (.mk a B::ts) s z k) :
    ∃ y w v l, execute P 25 s = PMF.pure y ∧ y.pc = s.pc+27 ∧ w.pc = s.pc+971 ∧
      PeelRAM.Entry a B y.mem ∧ Controller base (ts.length+1) xs y.mem ∧
      Linked P a B base ts.length xs y w v l ∧ 25+l+ticks (words a B)+2 ≤ k ∧
      execute P (25+l+ticks (words a B)) s = PMF.pure v := by
  cases h with
  | more head _ =>
    exact head.visit.called (Nat.le_add_right ..)

theorem Execution.saved (r : Execution P base xs ts s z k)
    (h : Layout floor base xs ts) (ready : Ready base xs ts s.mem)
    (live : s.halted = false) (installed : At P s.pc (image s.pc))
    (hj : j ≤ k) (hy : y ∈ (execute P j s).support) :
    y.mem 118 = (base : ℤ) ∧ WordsAt y.mem base (cw xs) ∧
      (∀ t ∈ ts, LayerJoin.Resident t.source.table y.mem) ∧
      ∀ q, 256 < q → (q < cursor base xs ∨ finish base xs ts ≤ q ∧ q < floor ∨
        (envelope ts xs.length).hi ≤ q) → y.mem q = s.mem q := by
  have frame := (r.returned live installed).writes.frame j hj y hy
  have unchanged (q : ℕ) (hi : 256 < q)
      (apart : q < cursor base xs ∨ finish base xs ts ≤ q ∧ q < floor ∨
        (envelope ts xs.length).hi ≤ q) : y.mem q = s.mem q := by
    apply frame
    intro hit
    have := high_frame h hi hit
    have := h.bound
    have := cursor_le base xs ts
    have endLe : finish base xs ts ≤ (envelope ts xs.length).hi ∨ ts = [] := by
      cases ts with
      | nil => exact .inr rfl
      | cons t ts =>
        have p := h.regions t List.mem_cons_self
        exact .inl (h.bound.trans (p.starts.trans ((PeelRAM.ptr_le t.source t.quota).trans
          (by rw [envelope]; exact le_max_left ..))))
    rcases endLe with le | eq
    · omega
    · subst ts
      rw [touched,Finset.mem_singleton,show ctl = 256 from rfl] at hit
      omega
  have c := ready.controller
  refine ⟨(frame _ (saves_base h c.high)).trans c.ptr,?_,?_,unchanged⟩
  · intro i
    have hi := c.high
    have lt := i.isLt.trans_le (cw_size xs).le
    exact (unchanged _ (by omega) (.inl (Nat.add_lt_add_left lt base))).trans (c.words i)
  · intro t ht
    have region := h.regions t ht
    exact PeelRAM.resident_transfer (ready.data t ht) (fun q hq =>
      unchanged q (region.valid.source hq).1
        (.inr (.inl ⟨region.below.source q hq,region.ends q hq⟩)))

theorem roots_fit {w : ℕ} (fit : ∀ t ∈ ts, t.source.table.coeffBits ≤ w) :
    ∀ x ∈ roots ts, ForestBound.Fits w x := by
  intro x hx
  obtain ⟨ys,mem,hit⟩ := List.mem_flatten.mp hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
  cases t with
  | mk a B =>
    exact ForestBound.fits_iff_size.mpr fun i =>
      (PeelRAM.answer_fits a B x hit i).trans (fit _ ht)

/-- A downstream consumer may read every chronological occurrence,
with a word bound independent of the number of repeated trees. -/
theorem Execution.read (r : Execution P base xs ts s z k) (i : Fin (roots ts).length)
    (c : Fin n) {w : ℕ} (fit : ∀ t ∈ ts, t.source.table.coeffBits ≤ w) :
    z.mem (base+(xs.length+i.val)*n+c.val) = (roots ts).get i c ∧
    mag (z.mem (base+(xs.length+i.val)*n+c.val)) ≤ w := by
  have data := r.result.words
  rw [show cw (xs++roots ts) = cw xs ++ cw (roots ts) from List.flatMap_append] at data
  have suffix := (split_words data).2
  rw [cw_size] at suffix
  have eq := (PeelRAM.words_iff ..).mp suffix i c
  rw [Nat.add_mul,← Nat.add_assoc,eq]
  exact ⟨rfl,(roots_fit fit _ (List.get_mem ..)).size c⟩

#print axioms Visit.called
#print axioms History.split
#print axioms History.call
#print axioms Execution.guard
#print axioms Execution.saved
#print axioms roots_fit
#print axioms Execution.read

end Forest
end CVPRelease.AppendRoots
