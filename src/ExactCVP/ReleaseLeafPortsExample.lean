import ExactCVP.ReleaseLeafPortsBoundary

/-! # Three children, a nonempty reverse slice, and two output records -/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

open EndLeaf.Boundary (three)
open RationalChart
open CVPRelease.Flow (Exit)

namespace Boundary

theorem three_mass : mass three = 192 := by
  have e : three.base.leaf = PickRow.Boundary.test (fun _ => false) :=
    EndLeaf.Boundary.sample_eq (fun _ => false)
  rw [mass,e]
  exact PickRow.Boundary.total_eq _

theorem three_stride : stride three = 582680415456 := by
  have e : three.base.leaf = PickRow.Boundary.test (fun _ => false) :=
    EndLeaf.Boundary.sample_eq (fun _ => false)
  rw [stride,e]
  decide

theorem three_count : three.reader.count = 582680415480 := by
  rw [count_eq,three_mass,three_stride]
  rfl

theorem three_full : LinearIndependent ℚ three.A.col := by
  change LinearIndependent ℚ (fun j : Fin 3 => fun i : Fin 3 => CenterBits.testBasis i j)
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [Fin.sum_univ_succ,CenterBits.testBasis,Exact.integer_eq,Exact.zero_eq] at h0 h1 h2
  fin_cases i <;> simp_all

#print axioms three_mass
#print axioms three_stride
#print axioms three_count
#print axioms three_full


open LeafBatch.Boundary (timeout later timeout_value later_value)

/-- Witness two different rows on the very same shared arrays. -/
private theorem signed_support :
    [three.reader.read three.M timeout,three.reader.read three.M later] ∈
      (LeafBatch.joint three 2).support := by
  unfold LeafBatch.joint
  rw [List.replicate_succ,List.mapM_cons]
  refine (PMF.mem_support_bind_iff ..).mpr ⟨_,(PMF.mem_support_map_iff ..).mpr
    ⟨timeout,TapeRAM.tapeLaw_mem timeout,rfl⟩,(PMF.mem_support_map_iff ..).mpr
    ⟨[three.reader.read three.M later],?_,rfl⟩⟩
  rw [List.replicate_succ,List.mapM_cons]
  exact (PMF.mem_support_bind_iff ..).mpr ⟨_,(PMF.mem_support_map_iff ..).mpr
    ⟨later,TapeRAM.tapeLaw_mem later,rfl⟩,(PMF.mem_support_map_iff ..).mpr
    ⟨[],(PMF.mem_support_pure_iff ..).mpr rfl,rfl⟩⟩


private theorem cells_of_pair {base : ℕ} {m : Memory} {w : LeafBatch.Row 3}
    (words : WordsAt m base ([3,-3,1] ++ vw w))
    (val : w 1 = 3 ∧ w 2 = -1) :
    WordsAt m base [3,-3,1] ∧ m (base+4) = 3 ∧ m (base+5) = -1 := by
  obtain ⟨left,right⟩ := ReverseRAM.array_append.mp words
  have cells := CenterRAM.coord_fields.mp right
  exact ⟨left,(cells 1).trans val.1,(cells 2).trans val.2⟩

private theorem pair_result {P : Program} {s : State} {a : Bases} {x : Exit (List (LeafBatch.Row 3))}
    (ret : Result three a 2 P s x)
    (label : x.value = [three.reader.read three.M timeout,three.reader.read three.M later]) :
    WordsAt x.state.mem (dest three a) [3,-3,1] ∧
      x.state.mem (dest three a + 4) = 3 ∧ x.state.mem (dest three a + 5) = -1 := by
  have words := ret.data
  rw [label,List.flatMap_cons,timeout_value,List.flatMap_cons,List.flatMap_nil,
    List.append_nil] at words
  exact cells_of_pair words later_value

private theorem pair_run {P : Program} {s : State} {a : Bases}
    (b : Layout three a) (h : Input three a 2 s.mem)
    (live : s.halted = false) (code : At P s.pc (combinedImage s.pc)) :
    ∃ z, Execution three a 2 P s z ∧
      ∃ x, Result three a 2 P s x ∧ x.state ∈ (run P x.ticks s).support ∧
        WordsAt x.state.mem (dest three a) [3,-3,1] ∧
        x.state.mem (dest three a + 4) = 3 ∧ x.state.mem (dest three a + 5) = -1 := by
  have good := LeafBatch.Boundary.three_valid 2 s.pc
  obtain ⟨z,_,e,_,seg,law,_,post⟩ := producer three_full good.positive good.original b h live code
  have supp := signed_support
  rw [← law] at supp
  obtain ⟨x,hx,label⟩ := (PMF.mem_support_map_iff ..).mp supp
  exact ⟨z,e,x,post x hx,seg.physical _ hx,pair_result (post x hx) label⟩


theorem three_dest : dest three (packed 258 3 1 3) = 582680415769 := by
  rw [dest,three_count]
  rfl

theorem three_layout : Layout three (packed 258 3 1 3) :=
  packed_layout three (p := 258) (by decide)

theorem signed_pair {P : Program} {s : State}
    (h : Input three (packed 258 3 1 3) 2 s.mem)
    (live : s.halted = false) (code : At P s.pc (combinedImage s.pc)) :
    let a := packed 258 3 1 3
    ∃ z, Execution three a 2 P s z ∧
        ∃ x, Result three a 2 P s x ∧ x.state ∈ (run P x.ticks s).support ∧
          WordsAt x.state.mem 582680415769 [3,-3,1] ∧
          x.state.mem 582680415773 = 3 ∧ x.state.mem 582680415774 = -1 ∧
          x.state.mem 219 = 582680415775 ∧ x.state.pc = s.pc+600 := by
  intro a
  obtain ⟨z,e,x,ret,hit,left,one,two⟩ := pair_run three_layout h live code
  have endAt := ret.cursor
  rw [three_dest] at left one two endAt
  exact ⟨z,e,x,ret,hit,left,one,two,endAt,ret.pc⟩

#print axioms signed_pair

/-- The prologue of the preceding test takes exactly 85 ticks.
The only indirect load sees the third inclusive sum, 192, at 260. -/
theorem three_ports {P : Program} {s z : State}
    (e : Execution three (packed 258 3 1 3) 2 P s z) :
    run P 85 s = PMF.pure z ∧ Ticket.Executed P writes s 85 [(260,192)] ∧
    z.mem 21 = 8 ∧ z.mem 20 = 24 ∧ z.mem 22 = 582680415456 ∧
    z.mem 201 = 582680415480 ∧ z.mem 253 = 310 ∧ z.mem 250 = 582680415766 ∧
    z.mem 219 = 582680415769 := by
  have path := e.call.paid.returned
  have obs := e.call.observed
  rw [three_mass,show ticks 192 = 85 by decide] at path obs
  obtain ⟨_,_,clog,front,back,rev,_,_,tape,_,vec,_,dst,_⟩ := e.ports
  rw [three_mass] at clog front rev
  rw [three_stride] at back
  have len := tape.len
  rw [three_count] at len vec dst
  exact ⟨path,obs,clog,front,back,len,rev,vec,dst⟩

#print axioms three_ports

end Boundary

end CVPRelease.LeafPorts
