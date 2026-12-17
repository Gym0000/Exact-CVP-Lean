import ExactCVP.ReleaseRootReturnData

/-! # Reconstructing all ListFuel.Start inputs from a physical return -/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)

open ForestLoop (Batch Ready cursor)

variable {m n H B F : ℕ} {D : Data m n} {raw : List (Coeff n)}
    {P : Program} {s z u : State} {v a : Memory}

/-- The only control words required from the forest are 117, 118 and
113. The interval bound is the extent of the actual occupied rows. -/
structure Back (D : Data m n) (H B F : ℕ) (raw : List (Coeff n)) (s : State) : Prop where
  stored : Stored D H s.mem
  base : H+14 ≤ B
  count : s.mem 117 = (raw.length:ℤ)
  ptr : s.mem 118 = (B:ℤ)
  free : s.mem 113 = (F:ℤ)
  rows : Edge.TableAt s.mem B raw.get
  used : B + raw.length*n ≤ F
  tail : Guest.Clean F s.mem
  live : s.halted = false

theorem Back.high (h : Back D H B F raw s) : H+14 ≤ F :=
  h.base.trans ((Nat.le_add_right ..).trans h.used)

theorem Back.read (h : Back D H B F raw s) : AppendRoots.readback n s.mem = raw := by
  change List.ofFn (Edge.tableView s.mem (s.mem 118).toNat (s.mem 117).toNat n) = raw
  rw [h.ptr,h.count,Int.toNat_natCast,Int.toNat_natCast]
  have eq : Edge.tableView s.mem B raw.length n = raw.get :=
    funext fun i => funext fun j => h.rows i j
  rw [eq,List.ofFn_get]

theorem Back.ordered (h : Back D H B F raw s) : CorrBatch.Rows s.mem B raw := by
  intro i x eq j
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp eq
  exact h.rows ⟨i,hi⟩ j

/-- Use the reservation invariant solely to prove that the *used*
rows precede the actual cursor. The controller supplies their count. -/
theorem of_ready {t : Batch} {step : ℕ} {C : Data m t.n} {xs : List t.Row}
    (old : Stored C H v) (base : H+14 ≤ t.base)
    (h : Ready t v step 0 xs s) : Back C H t.base (cursor s) xs s := by
  have fr : Kept t.base v s.mem := fun i lo => h.frame.old i lo
  have length : xs.length ≤ t.slots := by simpa using h.room
  exact ⟨old.keep fr base (h.frame.fixed 148 (by decide) (by decide)),base,
    h.control.stored,h.control.ptr,h.header.free,h.control.table,
    (Nat.add_le_add_left (Nat.mul_le_mul_right t.n length) t.base).trans h.low,h.clean,h.live⟩

theorem Stored.fit (h : Stored D H v) :
    Spill.Fits .restore H ports v (D.loadWidth B raw.length F) := by
  intro i hi
  have lt : i < D.words.length := hi
  have eq := wordsAt_get h.words i lt
  change bits (v (H+i)) ≤ _
  rw [eq]
  exact (D.word_fit (List.getElem_mem lt)).trans (by unfold Data.loadWidth; omega)

theorem Stored.snapshot (h : Stored D H v) (order : Spill.Ordered .restore H ports v a) :
    Spill.snapshot ports a = D.words := by
  apply List.ext_getElem (by rfl)
  intro i hi hj
  exact (wordsAt_get (Spill.reloaded_iff.mp order) i hi).symm.trans (wordsAt_get h.words i hj)

structure Prepared (D : Data m n) (H B F : ℕ) (raw : List (Coeff n))
    (P : Program) (s z : State) : Prop where
  back : Back D H B F raw s
  paid : Paid P H (D.loadWidth B raw.length F) loadOps loadWrites s z
  loaded : Spill.snapshot ports z.mem = D.words
  copied : z.mem 127 = s.mem 118 ∧ z.mem 128 = s.mem 117 ∧ z.mem 129 = s.mem 113
  start : D.Start B F raw z

theorem Prepared.frame (h : Prepared D H B F raw P s z) : Kept F s.mem z.mem :=
  fun i lo _ => h.paid.cert.frame i (by rw [mem_load]; omega)

theorem Prepared.dirty (h : Prepared D H B F raw P s z) : z.mem 126 = s.mem 126 :=
  h.paid.cert.frame _ (by rw [mem_load]; decide)

theorem prepare (h : Back D H B F raw s) (site : Guest.Placed P s.pc reload) :
    ∃ z, Prepared D H B F raw P s z := by
  have high := h.stored.inputs.high
  have ab : bits (s.mem 118) ≤ D.loadWidth B raw.length F := by
    rw [h.ptr]
    change B.size ≤ _
    unfold Data.loadWidth
    omega
  have ar : bits (s.mem 117) ≤ D.loadWidth B raw.length F := by
    rw [h.count]
    change raw.length.size ≤ _
    unfold Data.loadWidth
    omega
  have af : bits (s.mem 113) ≤ D.loadWidth B raw.length F := by
    rw [h.free]
    change F.size ≤ _
    unfold Data.loadWidth
    omega
  obtain ⟨z,r,order,p,c,f⟩ := reload_run high h.stored.pointer
    (h.stored.fit (raw:=raw)) ab ar af h.live site
  have words := h.stored.snapshot order
  have reg := words
  simp [Spill.snapshot,ports,Data.words] at reg
  obtain ⟨rm,rn,fields,matrix,target,moves,len,d,a,x,y,scale,b,q⟩ := reg
  have same (i : ℕ) (lo : 257 ≤ i) := r.cert.frame i (by rw [mem_load]; omega)
  have input := h.stored.inputs.keep (a:=z.mem) (fun i lo _ => same i lo)
  have low := h.base
  have top : H ≤ F := by have := h.high; omega
  refine ⟨z,h,r,words,⟨p,c,f⟩,⟨⟨rm,rn,fields⟩,d,x,y⟩,input.fieldsHigh,input.fields,
    input.valid,⟨a,scale,b,q⟩,input.positive,⟨matrix,target,moves,len,p.trans h.ptr,c.trans h.count,
      f.trans h.free⟩,⟨(Nat.le_succ _).trans input.matrixHigh,(Nat.le_succ _).trans input.targetHigh,
      input.movesHigh,?_,input.matrixEnd.trans top,input.targetEnd.trans top,input.movesEnd.trans top,
      h.used⟩,input.matrixHigh,input.targetHigh,input.matrix,input.target,input.moves,
      h.ordered.keep ?_,?_,r.path.live⟩
  · change 258 ≤ B
    omega
  · intro i lo _
    exact same i (by omega)
  · intro i lo
    change F ≤ i at lo
    exact (same i (by omega)).trans (h.tail i lo)

#print axioms Back.read
#print axioms of_ready
#print axioms prepare

end CVPRelease.RootReturn
