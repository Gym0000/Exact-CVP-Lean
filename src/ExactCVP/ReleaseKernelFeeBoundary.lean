import ExactCVP.ReleaseKernelFeeFamilies
import ExactCVP.ReleaseKernelFeeRun

/-!
# Boundary tests for the additive and factored estimates

The host contains the whole orientation at offset 17. The tests use an
empty guest because the early return never invokes it. The memory, time
and peak in the original state are arbitrary.
-/

namespace CVPRelease.KernelFee.Boundary

open LinftySVP.Algorithm (Program State run)
open GroupGate (Data Input)
open GroupGate.Test (emptyDim empty_input start zeroDraw singleton_total cap_zero
  signed signedStart signed_input signed_words exampleDraw)
open GroupKernel (growth price finish program)

/-- Altering only the old free address preserves the exact allocation
even when its new bit length exceeds every bound in the certificate. -/
theorem relocate {m n w b : ℕ} {D : Data m n} (d : GrowthSizes D w b) (p : ℕ) :
    growth {D with p} w = growth D w ∧ growth {D with p} w < G n b :=
  ⟨rfl, growth_lt (D := D) d⟩

/-- Zero dimensions, both lists empty, zero width, and no valid machine
entry. The scalar price estimate remains valid, including at K = 0. -/
theorem empty (s : State) (pc : s.pc = 0) :
    let D := {emptyDim 0 0 with p := 0}
    price D [] [] s 0 0 ≤ D.factor * Unit D.c [] 0 0 0 ∧ growth D 0 < G 0 0 := by
  intro D
  have d : Sizes D 0 s.pc ([] : Program).length 0 := by
    rw [pc]
    exact ⟨⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,le_rfl,le_rfl,le_rfl,le_rfl⟩
  have parity : ParityRows.magnitudeWidth D.xs.get ≤ 0 :=
    ParityRows.magnitudeWidth_le.mpr (fun _ j => Fin.elim0 j)
  exact ⟨price_le_raw d le_rfl parity [] 0,growth_lt d.toGrowthSizes⟩

def host : Program := List.replicate 17 .halt ++ program 17 [] ++ [.halt]

theorem site : Guest.Placed host 17 (program 17 []) := by
  intro i hi
  rw [host,List.getElem?_append_left (by simp; omega),List.getElem?_append_right (by simp)]
  simp

theorem host_bits : host.length.size ≤ 12 := by
  rw [host,List.length_append,List.length_append,List.length_replicate,GroupKernel.length]
  exact Nat.size_le.mpr (by decide)

/-- A singleton makes the tape deterministic. This executes the join
and routing arms using their actual time and step charges. -/
theorem singleton {m n w b : ℕ} {D : Data m n} {s : State}
    (input : Input D s.mem) (one : D.u = 1) (pc : s.pc = 17) (live : s.halted = false)
    (words : JoinEnvelope.Incoming D w) (d : Sizes D w s.pc host.length b) (a : D.Draw) :
    let cap := D.factor * Unit D.c [] 0 n b
    price D host [] s 0 w ≤ cap ∧
    ∃ z, FlagImage.Local host s z cap ∧ GroupEntry.Routed D host s (finish s.pc []) a z := by
  intro cap
  have here : Guest.Placed host s.pc (program s.pc []) := pc.symm ▸ site
  obtain ⟨v,k,path,o⟩ := GroupGate.Test.one_run input one live (gate_placed here) a
  have prefixRun : FlagImage.Local host s v (GroupEntry.pre D host s) :=
    ⟨⟨k,o.bound.trans (Nat.le_add_right ..),path⟩,
      o.time.trans (Nat.add_le_add_left (Nat.le_add_left ..) _),o.live⟩
  unfold program GroupCycle.program GroupEntry.program at here
  have arms := Compile.placed_right (Compile.placed_left here)
  rw [GroupGate.joint_length] at arms
  obtain ⟨z,tail,route⟩ := GroupEntry.choose input.layout o arms
  have bound := price_le d input words [] 0
  have le : GroupEntry.pre D host s + GroupEntry.overhead D s.pc (finish s.pc []) ≤ cap :=
    (Nat.le_add_right ..).trans bound
  have paid := prefixRun.join tail
  obtain ⟨j,hj,det⟩ := paid.run
  exact ⟨bound,z,⟨⟨j,hj.trans le,det⟩,paid.time.trans (Nat.add_le_add_left le _),paid.live⟩,route⟩

theorem routed (s : State) {v : ℕ} (hv : v.size ≤ 12) :
    let D := emptyDim 1 v
    let x := start D s
    let cap := D.factor * Unit D.c [] 0 0 12
    price D host [] x 0 0 ≤ cap ∧
    ∃ z, FlagImage.Local host x z cap ∧ GroupEntry.Routed D host x (finish x.pc []) (zeroDraw D) z := by
  intro D x cap
  have words : JoinEnvelope.Incoming D 0 :=
    JoinEnvelope.incoming_of_entries (fun _ _ i => Fin.elim0 i) (fun _ _ i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have right : D.v = v := List.length_replicate
  have d : Sizes D 0 x.pc host.length 12 :=
    ⟨⟨by decide,by decide,by change (1 : ℕ).size ≤ 12; decide,by rw [right]; exact hv⟩,by decide,
      Nat.size_le.mpr (by decide : 258 < 2^12),Nat.size_le.mpr (by decide : 17 < 2^12),host_bits⟩
  exact singleton (empty_input s (by decide : 0 < 1) v) rfl rfl rfl words d (zeroDraw D)

/-- Exactly 512 units reach the loop header with a zero credit word. -/
theorem at_limit (s : State) :
    let D := emptyDim 1 510
    ∃ z, FlagImage.Local host (start D s) z (D.factor * Unit D.c [] 0 0 12) ∧
      z.pc = 823 ∧ z.mem 135 = 0 ∧ z.mem 183 = 0 := by
  intro D
  have edge : D.total (zeroDraw D) = D.Q := (singleton_total 510).trans (cap_zero D).symm
  obtain ⟨_,z,paid,entry | miss⟩ := routed s (v := 510) (Nat.size_le.mpr (by decide))
  · have bal := entry.start.bank.credit
    rw [edge, Nat.sub_self, Nat.cast_zero] at bal
    exact ⟨z,paid,entry.pc,bal,entry.start.flag⟩
  · exact (miss.bad edge.le).elim

/-- One unit over quota takes the real early return. The old suffix
starting at 1291 is protected even when it contains arbitrary junk. -/
theorem one_more (s : State) :
    let D := emptyDim 1 511
    let x := start D s
    let cap := D.factor * Unit D.c [] 0 0 12
    ∃ z k, run host k x = PMF.pure z ∧ k ≤ cap ∧ z.time ≤ x.time + cap ∧
      z.pc = 3252 ∧ z.halted = false ∧ z.mem 173 = 1291 ∧
      z.mem 183 = 0 ∧ z.mem 184 = 0 ∧ z.mem 185 = 0 ∧
      ∀ j ≥ 1291, z.mem j = s.mem j := by
  intro D x cap
  have bad : ¬ D.Pass (zeroDraw D) := by
    change ¬ (emptyDim 1 511).total _ ≤ _
    rw [singleton_total,cap_zero]
    decide
  obtain ⟨_,z,paid,entry | miss⟩ := routed s (v := 511) (Nat.size_le.mpr (by decide))
  · exact (bad entry.ok).elim
  obtain ⟨k,hk,runAt⟩ := paid.run
  obtain ⟨_,_,_,done⟩ := miss.history
  have stop : GroupAbort.stop D = 1291 := by
    rw [GroupAbort.stop,cap_zero,show D.base = 267 from (by decide : BucketDraw.out 1 0 258 = 267)]
  refine ⟨z,k,runAt,hk,paid.time,done.pc,miss.live,done.free.trans (congrArg Nat.cast stop),
    done.miss,done.row,done.key,?_⟩
  intro j hj
  have hi : 256 < j := by omega
  exact (miss.high j hi (.inr (stop.le.trans hj))).trans (GroupGate.Test.install_high D _ j hi)

/-- A large first list may exceed the quota by arbitrarily many bits.
The bound pays for that list even on a rejecting draw. -/
theorem overflow (s : State) {u : ℕ} (hu : 512 < u) (v : ℕ) :
    let D := emptyDim u v
    let x := start D s
    let b := 12 + u.size + v.size
    (∀ a : D.Draw, ¬ D.Pass a) ∧ growth D 0 < G 0 b ∧
      price D host [] x 0 0 ≤ D.factor * Unit D.c [] 0 0 b := by
  intro D x b
  have left : D.u = u := List.length_replicate
  have right : D.v = v := List.length_replicate
  have data : GrowthSizes D 0 b :=
    ⟨Nat.zero_le _,Nat.zero_le _,by rw [left]; unfold b; omega,by rw [right]; exact Nat.le_add_left ..⟩
  have le : 12 ≤ b := by unfold b; omega
  have d := placed_sizes data (Nat.zero_le _) ((Nat.size_le.mpr
    (by decide : 258 < 2^12)).trans le) (host_bits.trans le) site
  refine ⟨fun a => ?_,growth_lt data,price_le_of_memory (s := x) d
    (empty_input s (by omega : 0 < u) v) (JoinEnvelope.Boundary.empty_widths s (by omega) v).1.le [] 0⟩
  unfold Data.Pass Data.total
  rw [left,cap_zero]
  omega

/-- A negative coefficient of exact width three survives the linked
gate. The returned bank also contains its actual signed projection. -/
theorem signed_entry (s : State) :
    let x := signedStart s
    let cap := signed.factor * Unit signed.c [] 0 1 12
    price signed host [] x 0 3 ≤ cap ∧
    ∃ z, FlagImage.Local host x z cap ∧ z.pc = 823 ∧ z.mem 261 = -5 ∧ z.mem 279 = -24 := by
  intro x cap
  have d : Sizes signed 3 x.pc host.length 12 :=
    ⟨⟨by decide,by decide,by decide,by decide⟩,by decide,
      Nat.size_le.mpr (by decide : 264 < 2^12),Nat.size_le.mpr (by decide : 17 < 2^12),host_bits⟩
  obtain ⟨bound,z,paid,entry | miss⟩ := singleton (signed_input s).1 rfl rfl rfl
    JoinEnvelope.Boundary.signed_data d exampleDraw
  · obtain ⟨v,k,o,frame⟩ := entry.history
    have old : x.mem 261 = -5 := by
      rw [show x.mem 261 = GroupGate.Test.payload s.mem 261 from
        GroupGate.Test.install_high signed _ _ (by decide)]
      simp [GroupGate.Test.payload,Finsupp.update_apply]
    obtain ⟨_,_,_,_,_,_,projection,_⟩ := signed_words o.output
    exact ⟨bound,z,paid,entry.pc,(entry.high 261 (by decide) (.inl (by decide))).trans old,
      (frame 279 (by decide)).trans projection⟩
  · exact (miss.bad GroupGate.Test.signed_pass).elim

#print axioms host
#print axioms relocate
#print axioms empty
#print axioms site
#print axioms singleton
#print axioms at_limit
#print axioms one_more
#print axioms overflow
#print axioms signed_entry

end CVPRelease.KernelFee.Boundary
