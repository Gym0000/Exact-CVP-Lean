import ExactCVP.ReleaseLeafBatchScan

/-! Every flat word has a specific load tick at the consumer site. -/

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

variable {base : ℕ} {xs : List ℤ}

private theorem offset (j : ℕ) (hj : j ≤ xs.length) (i : ℕ) (hi : i < j) :
    let l : Fin xs.length := ⟨xs.length-j+i,by omega⟩
    (Edge.loopLog (loadLog base xs) j hj)[1+i*6]? =
      some (some (Chunks.Access.read (base+l.val) (xs.get l))) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    intro l
    rw [Edge.loopLog]
    let a : Fin xs.length := ⟨j,hj⟩
    let tail := Edge.loopLog (loadLog base xs) j (Nat.le_of_succ_le hj)
    change ([none,some (Chunks.Access.read (base+a.rev.val) (xs.get a.rev)),none,none,none,none]
      ++ tail)[1+i*6]? = _
    cases i with
    | zero =>
      have eq : l = a.rev := by apply Fin.ext; simp [l,a,Fin.rev]
      rw [eq]
      rfl
    | succ i =>
      rw [List.getElem?_append_right (by simp; omega)]
      change tail[1+(i+1)*6-6]? = _
      rw [show 1+(i+1)*6-6 = 1+i*6 by omega]
      have eq : l = (⟨xs.length-j+i,by omega⟩ : Fin xs.length) := by
        apply Fin.ext
        change xs.length-(j+1)+(i+1) = xs.length-j+i
        omega
      rw [eq]
      exact ih (Nat.le_of_succ_le hj) i (by omega)

/-- Numbering ticks from zero at the start of the readback, tick
4 + 6*i fetches word i, including the sign. -/
theorem scanLog_get (base : ℕ) (xs : List ℤ) (l : Fin xs.length) :
    (scanLog base xs)[4+l.val*6]? =
      some (some (Chunks.Access.read (base+l.val) (xs.get l))) := by
  rw [scanLog,List.getElem?_append_right (by simp; omega)]
  change (Edge.loopLog _ _ _)[4+l.val*6-3]? = _
  rw [show 4+l.val*6-3 = 1+l.val*6 by omega]
  simpa using offset (base := base) xs.length le_rfl l.val l.isLt

theorem load_at (h : Chunks.Follows P s (scanLog base xs)) (l : Fin xs.length)
    (v : State) (hv : v ∈ (run P (4+l.val*6) s).support) :
    Chunks.indirect v.mem P[v.pc]? = some (.read (base+l.val) (xs.get l)) := by
  have lt : 4+l.val*6 < (scanLog base xs).length := by
    rw [scanLog_length,scanTicks]
    omega
  rw [h _ lt v hv]
  have atTick := scanLog_get base xs l
  rw [List.getElem?_eq_getElem lt] at atTick
  exact Option.some.inj atTick

/-- One physical readback attached directly to the return of the batch. -/
structure Scan (J : Job d r D c) (P : Program) (xs : List ℤ) (s z : State) : Prop where
  paid : Paid J P scanText s z (scanTicks (J.k*(15*d+r))) scanSet
  log : Chunks.Follows P s (scanLog J.dst xs)
  done : Stream J.dst xs 0 z.mem
  header : Header J.dst J.k (15*d+r) z.mem

variable {x : Exit (List (Row (15*d+r)))}

theorem consume (b : J.Layout) (res : Result J s x)
    (code : At P x.state.pc (fragment ctl (lowered scanText) x.state.pc)) :
    ∃ z, Scan J P (x.value.flatMap vw) x.state z := by
  have len : (x.value.flatMap vw).length = J.k*(15*d+r) := by rw [PickRow.flat_length,res.length]
  have fit : J.dst+(x.value.flatMap vw).length ≤ J.W.hi := by rw [len]; exact J.room.1
  obtain ⟨m,path,done,args,obs⟩ := scan_exact b.high fit J.room.2.1 J.room.2.2.1
    len res.ready.header res.data.words_zero res.data.small
  rw [len] at path
  obtain ⟨z,mem,paid⟩ := pay path rfl res.live code (by rw [res.pc,scan_size,Job.limit])
  exact ⟨z,paid,obs P x.state rfl res.live code,mem.symm ▸ done,mem.symm ▸ args⟩

theorem Scan.keep (a : Scan J P xs s z) (b : J.Layout) (ready : Ready J i j s.mem) :
    Ready J i j z.mem := by
  refine ⟨ready.total,ready.saved.frame ?_,input_keep b ready.input ?_⟩
  · intro l lo hi
    exact a.paid.frame l (fun h => (scan_low h).1.not_gt (by omega))
  · intro l lo ne
    exact a.paid.frame l (by rw [scanSet,Finset.mem_insert,mem_rg]; omega)

theorem Scan.loads (a : Scan J P xs s z) (l : Fin xs.length) :
    ∀ v ∈ (run P (4+l.val*6) s).support,
      Chunks.indirect v.mem P[v.pc]? = some (.read (J.dst+l.val) (xs.get l)) :=
  load_at a.log l

#print axioms scanLog_get
#print axioms consume
#print axioms Scan.loads

end CVPRelease.LeafBatch
