import ExactCVP.ReleaseLayerInitLink

/-! # Middle handoff and reuse of the retained matrix -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image, run → execute

namespace CVPRelease.LayerInit

/-- Drop all scratch descriptors, including those of the preceding level. -/
def Source.ofTable (a : RouteKeysRAM.Table) (p N : ℕ) : Source :=
  ⟨a.d,a.m,a.j,a.u,a.X,a.M,a.R,a.src,a.mat,a.paths,p,N⟩

noncomputable def nextSource (a : Source) : Source :=
  .ofTable (LayerJoin.nextTable a.table a.mid a.N) a.midWindow.hi a.N

abbrev MiddleResult (a : Source) := LayerJoin.MiddleResult a.table a.mid a.N

def middleBudget (a : Source) := ticks a.u + LayerJoin.middleTicks a.table
noncomputable def middleWrites (a : Source) := writes a ∪ LayerJoin.middleWrites a.table a.mid

/-- The postcondition includes the memory at the actual handoff. -/
def MiddleDone (a : Source) (m v : Mem) :=
  ∃ w, MiddleReady a m w ∧ MiddleResult a w v ∧ v 115 = (a.midWindow.hi : ℤ) ∧
    LayerJoin.Resident (nextSource a).table v

variable {a : Source} {m y v : Mem} {P : Image} {s w z : CPU} {k : ℕ}

theorem next_valid (h : Valid a) (high : MiddleHigh a) :
    Valid (nextSource a) ∧ MiddleHigh (nextSource a) := by
  have bound : (LayerJoin.hits a.table).length ≤ a.u := LayerJoin.hits_le _
  have mul := Nat.mul_le_mul_right a.n bound
  have top := h.matEnd
  have low := h.matHigh
  have pos := h.positive
  unfold MiddleHigh at high
  have endX : a.mid.newX+a.u*a.n = a.mid.newR := rfl
  have endR : a.mid.newR+a.u = a.midWindow.hi := rfl
  have start : a.p+a.n ≤ a.mid.newX := by
    simp only [Source.mid,Source.buffers,Source.table]
    omega
  constructor
  · change Valid (Source.ofTable _ _ _)
    refine ⟨?_,low,?_,?_,?_,?_,pos⟩
    · change 256 < a.mid.newX
      omega
    · change 256 < a.mid.newR
      omega
    · change a.mid.newX+(LayerJoin.hits a.table).length*a.n ≤ a.midWindow.hi
      omega
    · change a.mat+15*a.d*a.m ≤ a.midWindow.hi
      omega
    · change a.mid.newR+(LayerJoin.hits a.table).length ≤ a.midWindow.hi
      omega
  · change 257 < a.midWindow.hi+a.n
    omega

theorem middle_done (ready : MiddleReady a m y) (result : MiddleResult a y v) :
    MiddleDone a m v :=
  ⟨y,ready,result,(result.kept 115 (.inl (by decide))).trans ready.endPtr,
    ⟨result.resident.coeff,result.resident.matrix,result.resident.paths⟩⟩

/-- A composable run of the real concatenation including the table builder,
radix sort, dictionary scan, chronological pass, adapter and emitter. -/
theorem withMiddle_run (h : Valid a) (high : MiddleHigh a) (input : Input a m) :
    Runs a.midWindow withMiddle m (middleBudget a) (middleWrites a) (MiddleDone a m) := by
  refine (middle_run h high input).seq ?_
  intro y _ ready
  exact (LayerJoin.middle_run ready.space ready.entry).result
    (fun _ _ result => middle_done ready result)

abbrev MiddleLinked (P : Image) (s : CPU) (a : Source) :=
  Linked P s a a.u (2*a.u) middle LayerJoin.middle (LayerJoin.middleTicks a.table)
    (LayerJoin.middleWrites a.table a.mid) (MiddleReady a s.mem) (MiddleResult a)

theorem withMiddle_placed (h : Valid a) (high : MiddleHigh a) (input : Input a s.mem)
    (live : s.halted = false) (installed : At P s.pc (code withMiddle s.pc)) :
    ∃ w z k, MiddleLinked P s a w z k := by
  obtain ⟨w,init⟩ := middle_placed h high input live installed.first
  have ready := init.returned.value
  obtain ⟨z,k,run⟩ := link (post := MiddleResult a) h input init ready.space.free
    (LayerJoin.middle_run ready.space ready.entry) live installed
  exact ⟨w,z,k,run⟩

theorem middle_bound (a : Source) :
    middleBudget a ≤ (a.u+1)*(26+LayerJoin.stepRate a.n a.j a.table.pathBits) :=
  combined_steps le_rfl (LayerJoin.middle_bound a.table le_rfl)

theorem middle_time (l : MiddleLinked P s a w z k) :
    z.time ≤ s.time + (a.u+1)*joinedRate a.n a.j a.table.coeffBits a.table.pathBits
      a.u.size (2*a.N).size (address a a.u s.pc) :=
  l.time (by omega) (by change (lowered withMiddle).size < 512; rw [withMiddle_size]; decide)
    le_rfl (LayerJoin.middle_bound a.table le_rfl)

/-- The output addresses are directly usable with the original matrix.
Only the next loop's header update remains up to the caller. -/
theorem middle_reuse (h : Valid a) (high : MiddleHigh a) (l : MiddleLinked P s a w z k) :
    let b := nextSource a
    Valid b ∧ MiddleHigh b ∧ LayerJoin.Resident b.table z.mem ∧
    b.mat = a.mat ∧ b.M = a.M ∧ b.j = a.j-1 ∧
    z.mem 110 = (b.src : ℤ) ∧ z.mem 111 = (b.paths : ℤ) ∧ z.mem 115 = (b.p : ℤ) ∧
    z.mem 212 = (b.u : ℤ) ∧ 2*b.u ≤ a.u ∧ b.table.coeffBits ≤ a.table.coeffBits ∧
    b.table.pathBits ≤ a.table.pathBits := by
  obtain ⟨valid,hi⟩ := next_valid h high
  have out := l.returned.value
  have ready := l.initial.returned.value
  exact ⟨valid,hi,⟨out.resident.coeff,out.resident.matrix,out.resident.paths⟩,rfl,rfl,rfl,out.args.outX,out.args.outR,
    (out.kept _ (.inl (by decide))).trans ready.endPtr,out.emitted.input.args.count,out.widths⟩

end CVPRelease.LayerInit
