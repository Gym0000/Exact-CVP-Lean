import ExactCVP.ReleaseLeafBatchRead

/-! A paid downstream loop over the flat high-memory array. -/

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

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Chunks (Access indirect blockLog)
variable {W : Window} {base k n : ℕ} {xs : List ℤ}

def scanTicks (N : ℕ) := 3 + (N * (3+3) + 3)

/-- One entry for each tick. A descending counter selects increasing
flat indices. The first instruction of each loop body is a load. -/
def loadLog (base : ℕ) (xs : List ℤ) (l : Fin xs.length) : Edge.Log :=
  [some (.read (base+l.rev.val) (xs.get l.rev)),none,none]

def scanLog (base : ℕ) (xs : List ℤ) : Edge.Log :=
  [none,none,none] ++ Edge.loopLog (loadLog base xs) xs.length le_rfl

theorem scanLog_length (base : ℕ) (xs : List ℤ) :
    (scanLog base xs).length = scanTicks xs.length := by
  rw [scanLog,List.length_append,Edge.loopLog_length (ticks := 3) (fun _ => rfl)]
  rfl

theorem scan_low {l : ℕ} (hl : l ∈ scanSet) : 111 ≤ l ∧ l ≤ 256 := by
  rw [scanSet,Finset.mem_insert,mem_rg] at hl
  omega

theorem Header.keep (h : Header base k n m) (fr : SameOutside scanSet m u) : Header base k n u :=
  ⟨(fr 100 (by decide)).trans h.count,(fr 102 (by decide)).trans h.ptr,
    (fr 248 (by decide)).trans h.rank⟩

structure Stream (base : ℕ) (xs : List ℤ) (j : ℕ) (m : Memory) : Prop where
  one : m 111 = 1
  left : m 112 = (j : ℤ)
  ptr : m 113 = ((base + (xs.length-j) : ℕ) : ℤ)
  data : WordsAt m base xs

theorem scan_keep (hi : 256 < base) (a : WordsAt m base xs) (fr : SameOutside scanSet m u) :
    WordsAt u base xs := by
  intro l
  apply Eq.trans _ (a l)
  apply fr
  intro h
  have := (scan_low h).2
  omega

theorem Stream.control (hi : 256 < base) (a : Stream base xs j m) :
    Stream base xs j (m.update ctl 1) :=
  ⟨by simpa [Finsupp.update_apply,show ctl = 256 from rfl] using a.one,
   by simpa [Finsupp.update_apply,show ctl = 256 from rfl] using a.left,
   by simpa [Finsupp.update_apply,show ctl = 256 from rfl] using a.ptr,
   scan_keep hi a.data ((SameOutside.refl _ _).update (by decide) 1)⟩

theorem scan_start (hi : 256 < base) (fit : base+xs.length ≤ W.hi)
    (hk : k ≤ W.hi) (hn : n ≤ W.hi) (len : xs.length = k*n)
    (h : Header base k n m) (data : WordsAt m base xs) :
    ∃ u, Edge.ExactRun W (block beginOps) m u 3 scanSet ∧ Stream base xs xs.length u := by
  have safe : safeBlock W beginOps m := by
    have a : addressBits k ≤ (W.env 0).width := address_word hk
    have b : addressBits n ≤ (W.env 0).width := address_word hn
    have p : addressBits base ≤ (W.env 0).width := address_word (i := base) (by omega)
    have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
    simp [beginOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply,h.count,h.ptr,h.rank]
    omega
  have writes : writesIn scanSet beginOps m := by
    simp [beginOps,writesIn,Named.Op.lower,writeAddress,scanSet]
  have e := Edge.ExactRun.ofBlock beginOps safe writes
  refine ⟨_,e,?_,?_,?_,scan_keep hi data e.frame⟩
  all_goals simp [beginOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.ptr,h.count,h.rank,len]

theorem scan_step (hi : 256 < base) (fit : base+xs.length ≤ W.hi)
    (small : ∀ z ∈ xs, bits z ≤ W.width) (lt : j < xs.length) (a : Stream base xs (j+1) m) :
    ∃ u, Edge.ExactRun W (block fetchOps) m u 3 scanSet ∧ Stream base xs j u ∧
      u 114 = xs.get (Fin.rev ⟨j,lt⟩) := by
  let l : Fin xs.length := Fin.rev ⟨j,lt⟩
  have eq : l.val = xs.length-(j+1) := by simp [l,Fin.rev]
  have ptr : m 113 = ((base+l.val : ℕ) : ℤ) := by rw [eq,a.ptr]
  have word := a.data l
  have safe : safeBlock W fetchOps m := by
    have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
    have p : bits ((base+l.val : ℕ) : ℤ) ≤ (W.env 0).width := address_word (by omega)
    have left : bits ((j+1 : ℕ) : ℤ) ≤ (W.env 0).width := address_word (by omega)
    have v := data_word (small (xs.get l) (List.get_mem xs l))
    simp [fetchOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,operands,
      Finsupp.update_apply,a.one,a.left,ptr]
    simp at p left
    rw [show ((base : ℤ) + l.val).toNat = base + l.val by omega,word]
    omega
  have writes : writesIn scanSet fetchOps m := by
    simp [fetchOps,writesIn,Named.Op.lower,writeAddress,scanSet]
  have e := Edge.ExactRun.ofBlock fetchOps safe writes
  refine ⟨_,e,⟨?_,?_,?_,scan_keep hi a.data e.frame⟩,?_⟩
  · simp [fetchOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,a.one]
  · simp [fetchOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,a.one,a.left]
  · simp [fetchOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,a.one,ptr]
    omega
  · simp [fetchOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,ptr,-Nat.cast_add]
    exact word

theorem scan_visit (l : Fin xs.length) (a : Stream base xs (l.val+1) m) :
    Edge.Observed (block fetchOps) m (loadLog base xs l) := by
  have rev : l.rev.val = xs.length-(l.val+1) := by simp [Fin.rev]
  have ptr : m 113 = ((base+l.rev.val : ℕ) : ℤ) := by rw [rev,a.ptr]
  apply Edge.Observed.ops fetchOps (by simp [fetchOps,Named.Op.lower])
  simp only [fetchOps,blockLog,Named.Op.lower,instruction,indirect,loadLog,bank_address_zero,
    ptr,Int.toNat_natCast,a.data l.rev]

/-- The consumer works from this interface alone, with no job, request
or sample argument. Width and placement bounds are proof parameters. -/
theorem scan_exact (hi : 256 < base) (fit : base+xs.length ≤ W.hi)
    (hk : k ≤ W.hi) (hn : n ≤ W.hi) (len : xs.length = k*n)
    (h : Header base k n m) (data : WordsAt m base xs) (small : ∀ z ∈ xs, bits z ≤ W.width) :
    ∃ u, Edge.ExactRun W scanText m u (scanTicks xs.length) scanSet ∧
      Stream base xs 0 u ∧ Header base k n u ∧ Edge.Observed scanText m (scanLog base xs) := by
  obtain ⟨v,first,initial⟩ := scan_start hi fit hk hn len h data
  have step (j : ℕ) (s : Memory) (lt : j < xs.length) (a : Stream base xs (j+1) s) :
      ∃ u, Edge.ExactRun W (block fetchOps) s u 3 scanSet ∧ Stream base xs j u := by
    obtain ⟨u,e,next,_⟩ := scan_step hi fit small lt a
    exact ⟨u,e,next⟩
  have test (j : ℕ) (s : Memory) (a : Stream base xs j s) := a.left
  have stable (j : ℕ) (s : Memory) (a : Stream base xs j s) := Stream.control hi a
  have room : ctl < W.hi := by change 256 < W.hi; omega
  obtain ⟨u,loop,done,_⟩ := Edge.ExactRun.countdown (r := r[112]) (I := Stream base xs)
    room (by decide) (by omega : xs.length ≤ W.hi) test stable step initial
  have trace := Edge.Observed.countdown (reg := r[112]) (f := loadLog base xs) (I := Stream base xs)
    (fun _ => rfl : ∀ l, (loadLog base xs l).length = 3) test stable step
    (fun l _ a => scan_visit l a) initial
  have silent : Edge.Observed (block beginOps) m [none,none,none] :=
    Edge.Observed.ops beginOps (by simp [beginOps,Named.Op.lower]) rfl
  exact ⟨u,first.seq loop,done,h.keep (first.frame.trans loop.frame),silent.seq first rfl trace⟩

theorem scan_runs (hi : 256 < base) (fit : base+xs.length ≤ W.hi)
    (hk : k ≤ W.hi) (hn : n ≤ W.hi) (len : xs.length = k*n)
    (h : Header base k n m) (data : WordsAt m base xs) (small : ∀ z ∈ xs, bits z ≤ W.width) :
    Runs W scanText m (scanTicks xs.length) scanSet
      (fun u => Stream base xs 0 u ∧ Header base k n u) := by
  obtain ⟨u,e,done,args,_⟩ := scan_exact hi fit hk hn len h data small
  exact e.runs ⟨done,args⟩

#print axioms scanTicks
#print axioms scan_exact
#print axioms scan_runs

end CVPRelease.LeafBatch
