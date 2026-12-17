import ExactCVP.ReleaseCorrFuelBuild

/-! # The combined GridRAM and correction fuel run -/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open Grid (entryBits)
open DenomRAM (addrLen)

variable {m n p a i d g k j : ℕ} {A : Basis m n} {s u : Memory}
  {P : Program} {v z : State}

/-- The earlier payload ends just below a. This also protects every
high cell beyond the end of the new table. -/
theorem full_keep (high : 257 < a) (fr : SameOutside (fullWrites m n g a) s u) :
    (∀ r, 120 ≤ r → r ≤ 135 → r ≠ 126 → u r = s r) ∧
    (∀ r, 257 ≤ r → r < a → u r = s r) ∧
    (∀ r, a+2*GridRAM.count m n g ≤ r → u r = s r) := by
  refine ⟨?_,?_,?_⟩ <;> intros <;> apply fr <;> rw [mem_full] <;> omega

/-- Only the original fields, the dimensions, d, the free pointer and
the index are needed. The selected square is computed inside this call. -/
theorem full_run (src : 257 < p) (after : p+2+2*(m*n) ≤ a) (free : s 134 = (a:ℤ))
    (args : SelectArgs m n p d i s) (data : WordsAt s p (Spec.basisFields A))
    (hi : i < (GridRAM.output A).length) :
    let g := entryBits A
    Runs (gridWindow m n g p a d.size) fullText s (fullTicks m n g d.size)
      (fullWrites m n g a) (fun u =>
        Result A d (selected A i) u ∧ WordsAt u p (Spec.basisFields A) ∧
        WordsAt u a (GridRAM.pack (GridRAM.output A))) := by
  intro g
  refine (build_run src after free args data).seq ?_
  intro r _ built
  apply (grid_run src (by omega) built.args built.data built.grid hi).result
  exact fun _ _ h => ⟨h.out,h.input,h.grid⟩

/-- The state r is a live breakpoint at the end of GridRAM, on the same
host execution. Its descriptor is used by both observed indirect loads. -/
structure Full (A : Basis m n) (p a d i : ℕ) (P : Program) (v z : State) (k : ℕ) : Prop where
  paid : Paid (gridWindow m n (entryBits A) p a d.size) fullText
    (fullWrites m n (entryBits A) a) P v z k
  cost : k ≤ fullTicks m n (entryBits A) d.size
  result : Result A d (selected A i) z.mem
  split : ∃ r : State, ∃ l j, k = l+j ∧ r.pc = v.pc+102 ∧ r.halted = false ∧
    run P l v = PMF.pure r ∧ Built A p a d i r.mem ∧
    Paid (gridWindow m n (entryBits A) p a d.size) selectText writes P r z j ∧
    Selected A p a d i r.mem z.mem ∧
    Chunks.Follows P r (pickLog a i (GridRAM.term m n (entryBits A) i).1
      (GridRAM.term m n (entryBits A) i).2)

theorem full_placed (src : 257 < p) (after : p+2+2*(m*n) ≤ a) (free : v.mem 134 = (a:ℤ))
    (args : SelectArgs m n p d i v.mem) (data : WordsAt v.mem p (Spec.basisFields A))
    (hi : i < (GridRAM.output A).length) (live : v.halted = false)
    (here : At P v.pc (fullCode v.pc)) : ∃ z k, Full A p a d i P v z k := by
  obtain ⟨u,l,first,lc,built,_,pre⟩ := build_run src after free args data
  have high : 257 < a := by omega
  obtain ⟨w,j,second,jc,out,_,post⟩ := grid_run src high built.args built.data built.grid hi
  have both := first.seq second
  obtain ⟨z,hz,paid⟩ := place full_regular both (prefixIn_seq first pre post) rfl live here
  obtain ⟨r,hr,start⟩ := place build_regular first pre rfl live here.first
  have rest : At P r.pc (selectCode r.pc) := by rw [start.pc]; exact here.second
  obtain ⟨z',_,finish⟩ := place select_regular second post hr start.live rest
  have same : z' = z := by
    have eq := paid.law
    rw [run_add, start.law, PMF.pure_bind, finish.law] at eq
    exact (PMF.mem_support_pure_iff _ _).mp (show z' ∈ (PMF.pure z).support by rw [← eq]; simp)
  subst z'
  have rBuilt : Built A p a d i r.mem := hr.symm ▸ built
  have observed := grid_fetch high rBuilt.args rBuilt.grid hi start.live rest
  exact ⟨z,l+j,paid,Nat.add_le_add lc jc,hz.symm ▸ out.out,r,l,j,rfl,
    by rw [start.pc,build_size],start.live,start.law,rBuilt,finish,
    by rw [hr,hz]; exact out,observed⟩

theorem Full.time (h : Full A p a d i P v z k) :
    z.time ≤ v.time +
      fullTime m n (inputLength A) d.size (addrLen p) (addrLen a) (addrLen v.pc) := by
  have fit : entryBits A ≤ inputLength A := GridRAM.intrinsic A
  apply h.paid.bound (gridWidth_mono fit) _ (h.cost.trans (fullTicks_mono fit))
  rw [full_size]
  exact gridAddr_bound v.pc 207 fit

/-- The grid and correction fuel are both paid, with no supplied width or
table length. There is no restriction on the preceding or following code. -/
theorem full_release (src : 257 < p) (after : p+2+2*(m*n) ≤ a) (free : v.mem 134 = (a:ℤ))
    (args : SelectArgs m n p d i v.mem) (data : WordsAt v.mem p (Spec.basisFields A))
    (hi : i < (GridRAM.output A).length) (live : v.halted = false)
    (here : At P v.pc (fullCode v.pc)) :
    let g := entryBits A
    let T := fullTime m n (inputLength A) d.size (addrLen p) (addrLen a) (addrLen v.pc)
    let E := fullWrites m n g a
    ∃ z k, Full A p a d i P v z k ∧ run P k v = PMF.pure z ∧
      z.pc = v.pc+207 ∧ z.halted = false ∧ z.mem 126 = (CleanList.cap A d (selected A i) : ℤ) ∧
      WordsAt z.mem a (GridRAM.pack (GridRAM.output A)) ∧ WordsAt z.mem p (Spec.basisFields A) ∧
      k ≤ fullTicks m n (inputLength A) d.size ∧ DenomRAM.Billed P v z k ∧
      PrefixIn fullText v.mem k E ∧ SameOutside E v.mem z.mem ∧ z.time ≤ v.time + T ∧
      TapeRAM.PrefixSafe P v k T E ∧
      (∀ j ≤ k, ∀ b ∈ (run P j v).support,
        (∀ r, 120 ≤ r → r ≤ 135 → r ≠ 126 → b.mem r = v.mem r) ∧
        (∀ r, 257 ≤ r → r < a → b.mem r = v.mem r) ∧
        (∀ r, a+2*GridRAM.count m n g ≤ r → b.mem r = v.mem r)) ∧
      ∀ fuel, run P (k+fuel) v = run P fuel z := by
  intro g T E
  obtain ⟨z,k,h⟩ := full_placed src after free args data hi live here
  obtain ⟨_,_,_,_,_,_,_,_,_,out,_⟩ := h.split
  exact ⟨z,k,h,h.paid.law,by rw [h.paid.pc, full_size],h.paid.live,h.result.cap,
    out.grid,out.input,h.cost.trans (fullTicks_mono (GridRAM.intrinsic A)),h.paid.bill,
    h.paid.prefixIn,h.paid.frame,h.time,h.paid.safe h.time,
    fun j hj b hb => full_keep (by omega) (h.paid.written.frame j hj b hb),h.paid.resume⟩

#print axioms full_run
#print axioms full_placed
#print axioms Full.time
#print axioms full_release

end CVPRelease.CorrFuel
