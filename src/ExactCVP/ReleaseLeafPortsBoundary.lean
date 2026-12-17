import ExactCVP.ReleaseLeafPortsUnit
import ExactCVP.ReleaseLeafPortsTrace

/-! # Actual request boundaries, including simultaneous zero cut and count -/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

open LinftySVP.Algorithm (init run_add)
open EndLeaf.Boundary (host host_at)
open LeafBatch.Boundary (rankZero)

namespace Boundary

variable {d r D c k pc : ℕ} {q : Request d r D c} {a : Bases} {m u : Memory}
    {s z : State} {P : Program}

/-- A cut of zero uses the same real stride word and reserves zero
reverse tags. The reverse pointer coincides with the vector base. -/
theorem zero_cut {q : Request d r D 0} (hq : 0 < q.Q) (b : Layout q a)
    (h : Input q a k s.mem) (live : s.halted = false) (code : At P s.pc (image s.pc)) :
    ∃ z, Execution q a k P s z ∧ (job q a k s.pc).Input z.mem ∧
      q.reader.count = (q.nOrig^3+2)*Nat.clog 2 (mass q) ∧
      z.mem 22 = 0 ∧ z.mem 201 = z.mem 20 ∧ z.mem 253 = z.mem 250 ∧
      z.mem 254 = s.mem 254 ∧ z.mem 219 = z.mem 250 + ((15*d+r : ℕ) : ℤ) := by
  obtain ⟨z,e⟩ := placed hq b h live code
  obtain ⟨len,_,_,front,back,rev,_,_,tape,_,vec,_,dst,_⟩ := e.ports
  simp only [zero_mul,Nat.add_zero,Nat.cast_zero] at len back
  refine ⟨z,e,e.ready,len,back,?_,?_,e.call.paid.frame _ (by decide),?_⟩
  · rw [tape.len,len,front]
  · rw [rev,vec,len]
  · rw [dst,vec,Nat.cast_add]

/-- With no marks the only producer operations are its ten copies
and the three-instruction loop exit. No high word changes. -/
theorem zero_count (hq : 0 < q.Q) (b : Layout q a) (h : Input q a 0 s.mem)
    (live : s.halted = false) (code : At P s.pc (combinedImage s.pc)) :
    ∃ y z, Execution q a 0 P s y ∧ run P 13 y = PMF.pure z ∧
      run P (ticks (mass q)+13) s = PMF.pure z ∧ z.pc = s.pc+600 ∧ z.halted = false ∧
      LeafBatch.read (15*d+r) z.mem = [] ∧ (∀ l, 256 < l → z.mem l = s.mem l) := by
  obtain ⟨start,rest⟩ := placement code
  obtain ⟨y,e⟩ := placed hq b h live start
  have site : At P y.pc (LeafBatch.image y.pc) := by rw [e.call.exit_pc]; exact rest
  have lay := b.batch 0 s.pc
  obtain ⟨v,paid,head⟩ := LeafBatch.enter lay e.ready e.call.exit_pc e.call.paid.live site
  obtain ⟨z,off⟩ := LeafBatch.leave lay head
  have stop : run P 13 y = PMF.pure z := by
    rw [show 13 = 10+3 from rfl,run_add,paid.returned,PMF.pure_bind,off.span.run]
  refine ⟨y,z,e,stop,(e.call.paid.resume 13).trans stop,?_,off.path.live,?_,?_⟩
  · rw [off.path.pc,LeafBatch.loop_size,head.pc]
    rfl
  · have count : z.mem 100 = 0 := off.ready.saved.count
    simp [LeafBatch.read,count]
  · intro l hi
    exact (off.path.frame l (by simp; omega)).trans
      ((paid.frame l (by rw [LeafBatch.saveSet,mem_rg]; omega)).trans
        (e.call.paid.frame l (high_out hi)))

theorem rank_zero_mass : mass rankZero = 32 := by
  have pos := rankZero.base.variance_pos (LeafBatch.Boundary.zero_valid 0 0).positive
  have lim := IntegerTable.total_bounds (RationalReader.score rankZero.A rankZero.t rankZero.xs.get)
    rankZero.pos rankZero.base.variance 5 pos
  exact Nat.le_antisymm lim.2 lim.1

/-- A real nonempty request with one empty child, over any old scratch
and with arbitrary initial meters, relocation and continuation. -/
theorem dirty_zero (old : Memory) (pc clock peak : ℕ) (tail : Program) :
    let a := packed 258 0 0 1
    let P := host pc combined tail
    ∃ m, Input rankZero a 0 m ∧ (∀ j ∈ writes, m j = old j) ∧
      let s := {init m with pc := pc, time := clock, peak := peak}
      ∃ y z, Execution rankZero a 0 P s y ∧ run P 64 s = PMF.pure y ∧
        y.mem 204 = 32 ∧ y.mem 21 = 5 ∧ y.mem 201 = 15 ∧ y.mem 22 = 0 ∧
        y.mem 253 = 274 ∧ y.mem 250 = 274 ∧ y.mem 219 = 274 ∧
        run P 77 s = PMF.pure z ∧ z.pc = pc+600 ∧ LeafBatch.read 0 z.mem = [] ∧
        ∀ j, 259 ≤ j → z.mem j = old j := by
  intro a P
  obtain ⟨m,b,h,_,_,high,low⟩ := packed_input rankZero (p := 258) (by decide) 0 old
  refine ⟨m,h,low,?_⟩
  intro s
  obtain ⟨y,z,e,_,stop,site,_,read,kept⟩ := zero_count (q := rankZero) (s := s)
    (LeafBatch.Boundary.zero_valid 0 0).positive b h rfl (host_at pc combined tail)
  have path := e.call.paid.returned
  have out := e.call.out
  rw [rank_zero_mass,show ticks 32 = 64 by decide] at path stop
  rw [rank_zero_mass] at out
  refine ⟨y,z,e,path,out.mass,out.clog,out.tape.len,out.back,out.reverse,out.vec,out.dest,
    stop,site,read,?_⟩
  exact fun j hj => (kept j (by omega)).trans (high j hj)

#print axioms zero_cut
#print axioms zero_count
#print axioms rank_zero_mass
#print axioms dirty_zero

end Boundary

end CVPRelease.LeafPorts
