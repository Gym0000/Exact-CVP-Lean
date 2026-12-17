import ExactCVP.ReleaseRootReturnCode

/-! # Ordered RAM writes, reads and port assignments -/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)

open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open Spill (Reg)
open Chunks (indirect blockLog)

variable {H w i j : ℕ} {P : Program} {s z u : State} {v : Memory}

theorem publish_checked (high : 258 ≤ H) (ptr : v 113 = (H:ℤ)) :
    ∃ a, Spill.Checked (window H w) publish v a {20,113,148} ∧
      a 148 = (H:ℤ) ∧ a 113 = ((H+14:ℕ):ℤ) := by
  let W := window H w
  have top : W.hi = H+14 := rfl
  have hp : addressBits H ≤ (W.env 0).width := address_word (by omega)
  have hk : bits 14 ≤ (W.env 0).width := address_word (w:=W) (i:=14) (by omega)
  have safe : safeBlock W publish v := by
    simp [publish,safeBlock,safeOp,lower,instruction,eval,
      operands,memoryAddresses,Finsupp.update_apply,ptr,hp,hk]
    omega
  have wr : writesIn {20,113,148} publish v := by
    simp [publish,writesIn,lower,writeAddress]
  refine ⟨_,⟨safe,wr,rfl⟩,?_,?_⟩ <;>
    simp [publish,evalBlock,lower,eval,Finsupp.update_apply,ptr]

theorem copy_checked (high : 258 ≤ H) (base : bits (v 118) ≤ w)
    (num : bits (v 117) ≤ w) (free : bits (v 113) ≤ w) :
    ∃ a, Spill.Checked (window H w) copy v a {20,127,128,129} ∧
      a 127 = v 118 ∧ a 128 = v 117 ∧ a 129 = v 113 := by
  let W := window H w
  have top : W.hi = H+14 := rfl
  have hp := data_word (w:=W) base
  have hr := data_word (w:=W) num
  have hf := data_word (w:=W) free
  have safe : safeBlock W copy v := by
    simp [copy,Transfers.ops,Transfers.op,safeBlock,safeOp,lower,instruction,
      eval,operands,memoryAddresses,Finsupp.update_apply,hp,hr,hf]
    omega
  have wr : writesIn {20,127,128,129} copy v := by
    simp [copy,Transfers.ops,Transfers.op,writesIn,lower,writeAddress]
  refine ⟨_,⟨safe,wr,rfl⟩,?_,?_,?_⟩ <;>
    simp [copy,Transfers.ops,Transfers.op,evalBlock,lower,eval,Finsupp.update_apply]

/-- Save the original fourteen signed values verbatim. No hypothesis on
the high destinations is necessary for the machine computation. -/
theorem save_run (high : 258 ≤ H) (ptr : s.mem 113 = (H:ℤ))
    (fit : Spill.Fits .save H sources s.mem w) (live : s.halted = false)
    (site : Guest.Placed P s.pc save) :
    ∃ z, Paid P H w saveOps (saveWrites H) s z ∧
      Spill.Ordered .save H sources s.mem z.mem ∧
      z.mem 148 = (H:ℤ) ∧ z.mem 113 = ((H+14:ℕ):ℤ) := by
  obtain ⟨a,first,order⟩ := Spill.checked (W:=window H w) sources_ok high ptr le_rfl fit
  have same : a 113 = s.mem 113 := first.frame _ (sources_ok.pointer high)
  obtain ⟨b,last,pub,top⟩ := publish_checked (w:=w) high (same.trans ptr)
  have cert : Spill.Checked (window H w) saveOps s.mem b (saveWrites H) :=
    (first.enlarge Finset.subset_union_left).append (last.enlarge Finset.subset_union_right)
  obtain ⟨z,runZ,mem⟩ := placed cert sizes.1 live site
  refine ⟨z,runZ,?_⟩
  rw [mem]
  refine ⟨?_,pub,top⟩
  intro i hi
  exact (last.frame (H+i) (by simp; omega)).trans (order i hi)

/-- Restore from 148, leaving the actual three return registers intact.
There is no initialization requirement on any of the destination ports. -/
theorem reload_run (high : 258 ≤ H) (ptr : s.mem 148 = (H:ℤ))
    (fit : Spill.Fits .restore H ports s.mem w)
    (base : bits (s.mem 118) ≤ w) (num : bits (s.mem 117) ≤ w)
    (free : bits (s.mem 113) ≤ w) (live : s.halted = false)
    (site : Guest.Placed P s.pc reload) :
    ∃ z, Paid P H w loadOps loadWrites s z ∧
      Spill.Ordered .restore H ports s.mem z.mem ∧
      z.mem 127 = s.mem 118 ∧ z.mem 128 = s.mem 117 ∧ z.mem 129 = s.mem 113 := by
  obtain ⟨a,first,order⟩ := Spill.checked (W:=window H w) ports_ok high ptr le_rfl fit
  have eq (k : ℕ) (lo : 113 ≤ k) (hi : k ≤ 118) : a k = s.mem k := by
    apply first.frame
    change k ∉ Spill.writes .restore 148 0 ports
    exact fun bad => (show k ∉ loadWrites by rw [mem_load]; omega)
      (Finset.mem_union_left _ bad)
  have root := eq 118 (by decide) le_rfl
  have count := eq 117 (by decide) (by decide)
  have next := eq 113 le_rfl (by decide)
  obtain ⟨b,last,p,r,f⟩ := copy_checked (v:=a) (w:=w) high (by rwa [root])
    (by rwa [count]) (by rwa [next])
  have cert : Spill.Checked (window H w) loadOps s.mem b loadWrites :=
    (first.enlarge Finset.subset_union_left).append (last.enlarge Finset.subset_union_right)
  obtain ⟨z,runZ,mem⟩ := placed cert sizes.2 live site
  refine ⟨z,runZ,?_⟩
  rw [mem]
  refine ⟨?_,p.trans root,r.trans count,f.trans next⟩
  intro i hi
  have disjoint : ∀ x ∈ ports, x.val ∉ ({20,127,128,129} : Finset ℕ) := by
    simp [ports]
  exact (last.frame _ (disjoint _ (List.getElem_mem hi))).trans (order i hi)

#print axioms save_run
#print axioms reload_run

end CVPRelease.RootReturn
