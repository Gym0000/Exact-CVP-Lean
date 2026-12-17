import ExactCVP.ReleaseLeafBatchWalk

/-! Recovering the joint distribution from just the destination and two sizes. -/

namespace CVPRelease.LeafBatch

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open PickRow (Bases)
open EndLeaf (Request FreshLayout FreshInput FreshExecution freshWrites freshText)
open CVPRelease.Flow (Segment Exit)

variable {d r D c : ℕ}
variable {J : Job d r D c} {m u v : Memory} {i j : ℕ} {s z : State} {P : Program}

/-- The only descriptors read by the downstream code. -/
structure Header (base k n : ℕ) (m : Memory) : Prop where
  count : m 100 = (k : ℤ)
  ptr : m 102 = (base : ℤ)
  rank : m 248 = (n : ℤ)

/-- Memory-only observation. It has no request, label, shape or tape argument. -/
def flat (m : Memory) : List ℤ :=
  List.ofFn fun l : Fin ((m 100).toNat * (m 248).toNat) => m ((m 102).toNat + l.val)

/-- The rank parameter fixes the Lean type. The actual row stride and
the number of rows are read from the memory. -/
def read (n : ℕ) (m : Memory) : List (Row n) :=
  List.ofFn fun i : Fin (m 100).toNat => fun j =>
    m ((m 102).toNat + i.val * (m 248).toNat + j.val)

variable {n base k : ℕ} {xs : List (Row n)}

/-- In particular, zero-length records are distinguished by count. -/
theorem Header.read (h : Header base k n m) (len : xs.length = k)
    (data : WordsAt m base (xs.flatMap vw)) : read n m = xs := by
  subst k
  simp only [LeafBatch.read,h.count,h.ptr,h.rank,Int.toNat_natCast]
  refine Eq.trans ?_ (List.ofFn_get xs)
  apply congrArg List.ofFn
  funext l j
  exact CenterRAM.coord_fields.mp ((PickRow.records_iff base xs).mp data l) j

theorem Header.flat (h : Header base k n m) (len : xs.length = k)
    (data : WordsAt m base (xs.flatMap vw)) : flat m = xs.flatMap vw := by
  have size : (xs.flatMap vw).length = k*n := by rw [PickRow.flat_length,len]
  simp only [LeafBatch.flat,h.count,h.ptr,h.rank,Int.toNat_natCast,← size]
  exact (congrArg List.ofFn (funext data)).trans (List.ofFn_get _)

variable {x : Exit (List (Row (15*d+r)))} {μ : PMF (Exit (List (Row (15*d+r))))}

theorem Ready.header (a : Ready J i j m) : Header J.dst J.k (15*d+r) m :=
  ⟨a.saved.count,a.saved.base,(wordsAt_cons.mp a.input.arrays.reverse).1⟩

theorem Stored.words_zero {ls : List (Row (15*d+r))} (a : Stored J 0 ls m) :
    WordsAt m J.dst (ls.flatMap vw) := by
  have := a.words
  rwa [J.ptr_zero] at this

theorem Result.read (a : Result J s x) : read (15*d+r) x.state.mem = x.value :=
  a.ready.header.read a.length a.data.words_zero

theorem Result.flat (a : Result J s x) : flat x.state.mem = x.value.flatMap vw :=
  a.ready.header.flat a.length a.data.words_zero

theorem Result.addr (a : Result J s x) (l : Fin x.value.length) (t : Fin (15*d+r)) :
    x.state.mem (J.ptr l.val+t.val) = x.value.get l t :=
  CenterRAM.coord_fields.mp ((PickRow.records_iff J.dst x.value).mp a.data.words_zero l) t

theorem map_on {α β : Type} {p : PMF α} {f g : α → β}
    (h : ∀ x ∈ p.support, f x = g x) : p.map f = p.map g := by
  change p.bind (fun a => PMF.pure (f a)) = p.bind (fun a => PMF.pure (g a))
  exact CVPRelease.Flow.bind_on fun a ha => congrArg PMF.pure (h a ha)

theorem memory_law (dist : μ.map Exit.value = joint J.q J.k)
    (post : ∀ y ∈ μ.support, Header J.dst J.k (15*d+r) y.state.mem ∧
      y.value.length = J.k ∧ WordsAt y.state.mem J.dst (y.value.flatMap vw)) :
    μ.map (fun y => read (15*d+r) y.state.mem) = joint J.q J.k ∧
    μ.map (fun y => flat y.state.mem) = (joint J.q J.k).map (List.flatMap vw) := by
  constructor
  · refine Eq.trans (map_on ?_) dist
    intro y hy
    obtain ⟨h,len,data⟩ := post y hy
    exact h.read len data
  · rw [← dist,PMF.map_comp]
    apply map_on
    intro y hy
    obtain ⟨h,len,data⟩ := post y hy
    exact h.flat len data

theorem Batch.law (a : Batch J P s μ) (b : J.Layout) :
    μ.map (fun y => read (15*d+r) y.state.mem) = joint J.q J.k ∧
    μ.map (fun y => flat y.state.mem) = (joint J.q J.k).map (List.flatMap vw) := by
  apply memory_law a.distribution
  intro y hy
  have r := (a.path y hy).result b
  exact ⟨r.ready.header,r.length,r.data.words_zero⟩

#print axioms flat
#print axioms read
#print axioms Result.addr
#print axioms Batch.law

end CVPRelease.LeafBatch
