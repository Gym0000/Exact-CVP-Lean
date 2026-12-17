import ExactCVP.ReleaseDirectPickCost

/-! # Placing the full picker and identifying its actual search entry -/

namespace CVPRelease.DirectPick

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_length fragment_seq)
open RSA.Machine.Primitives (coinFree)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (Fits TableAt RowAt ExactRun)
open ScoreRAM (clearedX clearedV)

open FlagImage (Local)
open LinftySVP.Algorithm (run_add)

variable {m n u w : ℕ} {d : Site} {A : Basis m n} {t : Fin m → ℚ}
  {xs : List (Coeff n)} {P : Program} {s a z : State}

/-- The split at tick 16 of the very same run. The descriptor is resident
throughout the remainder and 217 and 225 already point to their final values. -/
structure Scan (d : Site) (A : Basis m n) (t : Fin m → ℚ) (xs : List (Coeff n))
    (P : Program) (s a z : State) : Prop where
  init : run P 16 s = PMF.pure a
  pc : a.pc = s.pc+16
  live : a.halted = false
  code : At P a.pc (SparsePairs.searchProgram a.pc)
  setupFrame : SameOutside regs s.mem a.mem
  ready : SparsePairs.Resident (bases d xs.length n) A t xs [0] 0 a.mem
  out : Pointers d xs.length n a.mem
  path : run P (SparsePairs.searchTicks xs.length m n) a = PMF.pure z
  saved : SparsePairs.Preserved P a (bases d xs.length n) A t xs [0] 0
  frame : SameOutside (SparsePairs.searchWrites (bases d xs.length n) xs.length n) a.mem z.mem
  result : SparsePairs.Result (bases d xs.length n) A t xs [0] 0 z.mem

theorem Scan.law (r : Scan d A t xs P s a z) :
    run P (ticks xs.length m n) s = PMF.pure z := by
  rw [ticks,run_add,r.init,PMF.pure_bind,r.path]

theorem Scan.answer (r : Scan d A t xs P s a z) (h : Input d A t xs s.mem) :
    Result d A t xs z.mem :=
  complete h r.out ((r.setupFrame.mono Finset.subset_union_left).trans
    (r.frame.mono Finset.subset_union_right)) r.frame r.result

theorem scan (h : Input d A t xs s.mem) (f : FitsInput w A t xs)
    (live : s.halted = false) (site : At P s.pc (program s.pc)) :
    ∃ a z, Scan d A t xs P s a z := by
  have room : finish d xs.length n ≤ (arena d A t w xs.length).hi := le_rfl
  obtain ⟨v,prep,ready,ptr⟩ := prepare h room
  rw [split] at site
  obtain ⟨a,mem,pc,alive,span⟩ := prep.steps s rfl
  have start := (span P live site.left _ le_rfl).run
  have entry := site.right
  rw [setup_size] at pc
  rw [fragment_length,setup_size,← pc] at entry
  subst v
  have lay := h.bounds.layout room
  obtain ⟨z,ret,res,keep,_⟩ := SparsePairs.list_placed (P:=P) (a:=a)
    (xs:=xs) (ys:=[0]) (h:=0) (A:=A) (t:=t) (H:=finish d xs.length n) (w:=w)
    (D:=bases d xs.length n) lay ready (row_fit f) singleton_fit zero_fit
    (alive live) entry (L:=a.pc+129) le_rfl
  have fr := ret.frame _ le_rfl z (by rw [ret.run_eq]; simp)
  refine ⟨a,z,start,pc,alive live,entry,prep.frame,ready,ptr,?_,keep,?_,res⟩
  · simpa only [List.length_singleton,Nat.mul_one] using ret.run_eq
  · simpa only [List.length_singleton,Nat.mul_one] using fr

abbrev Paid (d : Site) (u m n w : ℕ) (P : Program) (s z : State) :=
  ScoreRAM.Returned (finish d u n) (s.pc+145) (width w u) m n P s z 145
    (ticks u m n) (tickBound u m n) (writes d u n)

theorem paid_path (h : Input d A t xs s.mem) (f : FitsInput w A t xs)
    (live : s.halted = false) (site : At P s.pc (program s.pc)) :
    ∃ z, Paid d xs.length m n w P s z ∧
      ExactRun (window d xs.length m n w) text s.mem z.mem
        (ticks xs.length m n) (writes d xs.length n) := by
  obtain ⟨v,path⟩ := signed_path h f
  obtain ⟨z,ret,mem⟩ := ScoreRAM.returned_of_path (P:=P) (s:=s)
    (H:=finish d xs.length n) (L:=s.pc+145) (w:=width w xs.length)
    (m:=m) (n:=n) (t:=text) (post:=fun b => b = v) path rfl
    (rate xs.length m n) live site (by rw [size])
  rw [size] at ret
  exact ⟨z,ret,mem.symm ▸ path⟩

/-- One return state witnesses the physical clock bound, exact library
semantics, and direct application of the sparse list search. -/
structure Placed (d : Site) (A : Basis m n) (t : Fin m → ℚ) (xs : List (Coeff n))
    (w : ℕ) (P : Program) (s z : State) : Prop where
  input : Input d A t xs s.mem
  paid : Paid d xs.length m n w P s z
  exactRun : ExactRun (window d xs.length m n w) text s.mem z.mem
    (ticks xs.length m n) (writes d xs.length n)
  phases : ∃ a, Scan d A t xs P s a z
  result : Result d A t xs z.mem
  every : ∀ i ≤ ticks xs.length m n, ∀ v ∈ (run P i s).support,
    Protected d xs.length n s.mem v.mem
  time : z.time ≤ s.time + price d xs.length m n w s.pc

theorem placed (h : Input d A t xs s.mem) (f : FitsInput w A t xs)
    (live : s.halted = false) (site : At P s.pc (program s.pc)) :
    ∃ z, Placed d A t xs w P s z := by
  obtain ⟨a,z,ph⟩ := scan h f live site
  obtain ⟨y,r,path⟩ := paid_path h f live site
  have eq : y = z := (PMF.mem_support_pure_iff _ _).mp
    (show y ∈ (PMF.pure z).support by rw [← ph.law,r.run_eq]; simp)
  subst y
  exact ⟨z,h,r,path,⟨a,ph⟩,ph.answer h,fun i hi v hv => protect h (r.frame i hi v hv),
    r.time.trans (Nat.add_le_add_left (charge_le ..) _)⟩

theorem execute (h : Input d A t xs s.mem)
    (live : s.halted = false) (site : At P s.pc (program s.pc)) :
    ∃ z, Placed d A t xs (dataWidth d m n xs.length s.mem) P s z :=
  placed h h.fits live site

theorem Placed.frame (r : Placed d A t xs w P s z) :
    Protected d xs.length n s.mem z.mem := protect r.input r.exactRun.frame

theorem Placed.library (r : Placed d A t xs w P s z) :
    Runs (window d xs.length m n w) text s.mem (ticks xs.length m n)
      (writes d xs.length n) (fun v => v = z.mem ∧ Result d A t xs v) ∧
    PrefixIn text s.mem (ticks xs.length m n) (writes d xs.length n) :=
  ⟨r.exactRun.runs ⟨rfl,r.result⟩,r.exactRun.writes⟩

theorem Placed.reached (r : Placed d A t xs w P s z) :
    z ∈ (run P (ticks xs.length m n) s).support := by rw [r.paid.run_eq]; simp

theorem Placed.localRun (r : Placed d A t xs w P s z) :
    Local P s z (price d xs.length m n w s.pc) :=
  ⟨⟨_,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks r.reached r.paid.live).trans r.time),
    r.paid.run_eq⟩,r.time,r.paid.live⟩

theorem Placed.resume (r : Placed d A t xs w P s z) (k : ℕ) :
    run P (ticks xs.length m n+k) s = run P k z := by
  rw [run_add,r.paid.run_eq,PMF.pure_bind]

#print axioms scan
#print axioms paid_path
#print axioms placed
#print axioms execute
#print axioms Placed.library
#print axioms Placed.localRun
#print axioms Placed.resume

end CVPRelease.DirectPick
