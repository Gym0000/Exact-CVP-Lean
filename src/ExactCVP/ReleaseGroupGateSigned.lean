import ExactCVP.ReleaseGroupGateCases

/-! # Signed full execution and a real slice at the next PC -/

namespace CVPRelease.GroupGate

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open Edge (TableAt RowAt ExactRun)
open GroupBuild (Below)
open TileRows (hashPairs chosen)
open FlexBucket (emitted pairedIDs)

namespace Test

def signed : Data 1 1 :=
  ⟨CVP.Parameters.paper,⟨![![2]],![-1],![4]⟩,[![-5]],[![2]],![-3],
    258,259,260,261,262,263,264⟩

def exampleDraw := zeroDraw signed

noncomputable def payload (s : Memory) : Memory :=
  let x := (((s.update 132 0).update 258 2).update 259 (-1)).update 260 4
  ((x.update 261 (-5)).update 262 2).update 263 (-3)

noncomputable def signedStart (s : State) : State := start signed {s with mem := payload s.mem}

theorem signed_input (s : State) :
    Input signed (signedStart s).mem ∧ (signedStart s).mem 132 = 0 := by
  obtain ⟨e,p⟩ := installed signed (payload s.mem)
  have l : Layout signed := by
    refine ⟨by decide,by decide,?_,?_,?_,?_,?_,?_⟩ <;> constructor <;> decide
  have same (i : ℕ) (hi : 256 < i) : (signedStart s).mem i = payload s.mem i :=
    install_high signed _ _ hi
  refine ⟨⟨l,⟨p,?_,?_,?_,?_,?_,?_⟩,e⟩,?_⟩
  · intro i j
    fin_cases i; fin_cases j
    norm_num [signed,same,payload,Finsupp.update_apply]
  · intro j
    fin_cases j
    norm_num [signed,same,payload,Finsupp.update_apply]
  · intro j
    fin_cases j
    norm_num [signed,same,payload,Finsupp.update_apply]
  · intro i j
    change Fin 1 at i
    fin_cases i; fin_cases j
    norm_num [signed,same,payload,Finsupp.update_apply]
    rfl
  · intro i j
    change Fin 1 at i
    fin_cases i; fin_cases j
    norm_num [signed,same,payload,Finsupp.update_apply]
    rfl
  · intro j
    fin_cases j
    norm_num [signed,same,payload,Finsupp.update_apply]
  · simp [signedStart,start,install,payload,Finsupp.update_apply]

def withSlice : Program :=
  List.replicate 17 .halt ++ (jointProgram 17 ++ sliceProgram 787) ++ [.halt]

theorem withSlice_at : At withSlice 17 (jointProgram 17) ∧ At withSlice 787 (sliceProgram 787) := by
  have main : At withSlice 17 (jointProgram 17 ++ sliceProgram 787) := by
    intro i hi
    rw [withSlice,List.getElem?_append_left (by simp at hi ⊢; omega),
      List.getElem?_append_right (by simp)]
    simp
  have next := main.right
  rw [joint_length] at next
  exact ⟨main.left,next⟩

theorem signed_pass : signed.Pass exampleDraw := by decide

theorem signed_valid : 0 < (chosen (hashPairs exampleDraw signed.xs)).length := by decide

theorem signed_words {z : Memory} (o : Output signed exampleDraw z) :
    z 255 = 0 ∧ z 251 = 1021 ∧ z 22 = 1 ∧ z 224 = 274 ∧ z 248 = 276 ∧ z 249 = 288 ∧
    z 279 = -24 ∧ z 280 = 0 ∧ z 282 = -6 ∧ readIDs z = [(0,0)] := by
  have b := o.built signed_pass
  have p := (o.input signed_pass).ports
  have mid := b.material.mid ⟨0,by decide⟩ 0
  have delta := b.material.delta ⟨0,by decide⟩ 0
  have other := b.other.out ⟨0,by decide⟩ 0
  have cast {i j : ℕ} {x y : ℤ} (h : z i = x) (a : i = j) (v : x = y) : z j = y :=
    a ▸ h.trans v
  refine ⟨o.decision.1.mpr signed_pass,o.balance.trans (by decide),
    (o.handoff signed_pass).count,p.ids.trans (by decide),p.free.trans (by decide),
    b.next.trans (by decide),cast mid ?_ ?_,cast delta ?_ ?_,cast other ?_ ?_,?_⟩
  all_goals first | decide | rw [o.read,ite_eq_left signed_pass]; decide

/-- A singleton draw has no random bits. The execution returns from
group building at 787, enters extraction there, and stops immediately
before the host halt at 900. No blank word or preloaded 209 is assumed. -/
theorem signed_slice (s : State) :
    ∃ y z k j, run withSlice k (signedStart s) = PMF.pure y ∧ y.pc = 787 ∧
      y.mem 255 = 0 ∧ y.mem 251 = 1021 ∧ y.mem 22 = 1 ∧
      y.mem 279 = -24 ∧ y.mem 280 = 0 ∧ y.mem 282 = -6 ∧
      run withSlice (k+j) (signedStart s) = PMF.pure z ∧ z.pc = 900 ∧ z.halted = false ∧
      z.mem 133 = 1 ∧ z.mem 134 = 282 ∧ z.mem 136 = 288 ∧ z.mem 249 = 292 ∧
      z.mem 288 = -24 ∧ z.mem 289 = 0 ∧ z.mem 290 = 0 ∧ z.mem 291 = 0 ∧
      Pending signed exampleDraw z.mem := by
  obtain ⟨h,idx⟩ := signed_input s
  obtain ⟨y,k,det,d⟩ := one_run h rfl rfl withSlice_at.1 exampleDraw
  have pc : y.pc = 787 := d.pc
  obtain ⟨flag,bal,count,_,_,_,mid,delta,other,_⟩ := signed_words d.output
  have place : At withSlice y.pc (sliceProgram y.pc) := by rw [pc]; exact withSlice_at.2
  obtain ⟨z,ret,pick,_⟩ := d.extract h flag idx signed_valid place
  obtain ⟨_,rows⟩ := pick.output
  have wm := rows.mid.table ⟨0,by decide⟩ 0
  have wz := rows.delta.table ⟨0,by decide⟩ 0
  have ids := rows.payload ⟨0,by decide⟩
  have cast {i j : ℕ} {x y : ℤ} (h : z.mem i = x) (a : i = j) (v : x = y) : z.mem j = y :=
    a ▸ h.trans v
  refine ⟨y,z,k,sliceTicks 1 1,det,pc,flag,bal,count,mid,delta,other,?_,?_,ret.live,
    pick.count.trans (by decide),pick.other.trans (by decide),pick.frontier.trans (by decide),
    pick.next.trans (by decide),cast wm ?_ ?_,cast wz ?_ ?_,cast ids.1 ?_ ?_,cast ids.2 ?_ ?_,
    pick.pending d.pending⟩
  · rw [LinftySVP.Algorithm.run_add,det,PMF.pure_bind]
    exact ret.result
  · rw [ret.pc,pc]
  all_goals decide

end Test

#print axioms Test.withSlice
#print axioms Test.withSlice_at
#print axioms Test.signed_pass
#print axioms Test.signed_valid
#print axioms Test.signed_input
#print axioms Test.signed_words
#print axioms Test.signed_slice

end CVPRelease.GroupGate
