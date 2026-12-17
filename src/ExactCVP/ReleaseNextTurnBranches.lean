import ExactCVP.ReleaseNextTurnWidths

/-! # The real guard, tag tests and absolute exit jumps -/

namespace CVPRelease.NextTurn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open TurnTable (Request)
open Edge (Log)
open GridRAM (PairAt)
open FlagImage (Local)
open DenomRAM (addrLen addrLen_eq)

variable {P : Program} {s t : State} {e : Exits} {B d k x y dest : ℕ} {r : Request}
  {l : Log} {R E : Finset ℕ} {os : Ops} {u : Memory}

/-- A charged live handoff with the complete path, at the exact continuation. -/
structure Exit (P : Program) (s t : State) (dest B : ℕ) (l : Log) (R E : Finset ℕ) : Prop
    extends Paid P s t B l R E where
  pc : t.pc = dest

theorem Exit.localRun (h : Exit P s t dest B l R E) : Local P s t (budget B l.length) :=
  h.toPaid.localRun

theorem Checked.depart (h : Checked B os s.mem u l R E)
    (one : u 20 = 1) (small : dest.size ≤ B)
    (live : s.halted = false) (here : At P s.pc (image os s.pc))
    (endAt : P[s.pc+l.length]? = some (.jmpPos 20 dest)) :
    ∃ t, Exit P s t dest B (l ++ [none]) (R ∪ {20}) E ∧ t.mem = u := by
  obtain ⟨v,a,mem,pc,_⟩ := h.place live here
  obtain ⟨t,b,eq,next⟩ := Paid.jump (B:=B) (r:=20) (w:=1) (by decide)
    (by rw [mem]; exact one) (by rw [Nat.size_one]; omega) (by omega : dest.size ≤ B+9)
    a.live (by rw [pc]; exact endAt)
  have joined := a.join b
  rw [Finset.union_empty] at joined
  exact ⟨t, ⟨joined,next⟩,eq.trans mem⟩

def doneBits (pc target : ℕ) := addrLen pc + addrLen target
def doneLog : Log := [none,none,none]

/-- No hypothesis about the cursor, heap, labels, rank or scratch. -/
theorem done (zero : s.mem 151 = 0) (live : s.halted = false)
    (here : At P s.pc (code s.pc e)) :
    ∃ t, Exit P s t e.donePC (doneBits s.pc e.donePC) doneLog {151,20} {20} ∧
      Local P s t (budget (doneBits s.pc e.donePC) 3) ∧ t.mem 20 = 1 ∧
      t.mem 151 = 0 ∧ t.mem 150 = s.mem 150 := by
  let B := doneBits s.pc e.donePC
  have Bval : B = s.pc.size + e.donePC.size := by
    unfold B doneBits
    rw [addrLen_eq,addrLen_eq,addr_eq,addr_eq]
  have site := layout here
  obtain ⟨a,p,am,ap⟩ := Paid.jump (w:=0) (by decide : 151 < 256) zero
    (by rw [Nat.size_zero]; omega : (0:ℕ).size ≤ B+9)
    (offset (by omega) (by decide : 3 ≤ 32)) live site.first
  change a.pc = s.pc+1 at ap
  obtain ⟨u,h,unit⟩ := stop_checked B a.mem
  obtain ⟨t,q,tm⟩ := h.depart unit (by omega : e.donePC.size ≤ B) p.live
    (by rw [ap]; exact site.stop) (by rw [ap]; exact site.done)
  have paid : Paid P s t B doneLog {151,20} {20} :=
    (p.join q.toPaid).mono (by decide) (by decide)
  exact ⟨t,⟨paid,q.pc⟩,paid.localRun,tm.symm ▸ unit,
    (paid.frame 151 (by decide)).trans zero, paid.frame 150 (by decide)⟩

def headLog (d : ℕ) (r : Request) : Log := [none] ++ fetchLog d r ++ [none]

/-- Fetch all three words, publish both counters and test the tag. -/
theorem Head.fetch (h : Head d k r s.mem) (hp : s.pc.size ≤ B) (hd : d.size ≤ B)
    (hk : (k+1).size ≤ B) (ht : r.kind ≤ 2) (hx : r.x.size ≤ B) (hy : r.y.size ≤ B)
    (live : s.halted = false) (site : Layout P s.pc e) :
    ∃ t, Paid P s t B (headLog d r) (fetchReads d) fetchWrites ∧ Loaded d k r t.mem ∧
      t.pc = if 0 < r.kind then s.pc+17 else s.pc+13 := by
  obtain ⟨a,p,am,ap⟩ := Paid.jump (by decide : 151 < 256) h.count
    (by omega : (k+1).size ≤ B+9) (offset hp (by decide : 3 ≤ 32)) live site.first
  rw [ite_eq_left (Nat.succ_pos _)] at ap
  have ha : Head d k r a.mem := am.symm ▸ h
  obtain ⟨u,cert,out⟩ := fetch_checked ha hd hk ht hx hy
  obtain ⟨v,q,vm,vp,_⟩ := cert.place p.live (by rw [ap]; exact site.fetch)
  have vp' : v.pc = s.pc+12 := by rw [vp,ap]; rfl
  have small : r.kind.size ≤ 2 := Nat.size_le.mpr (by omega)
  obtain ⟨t,z,tm,tp⟩ := Paid.jump (by decide : 21 < 256) (show v.mem 21 = (r.kind:ℤ) by
    rw [vm]; exact out.tag) (by omega : r.kind.size ≤ B+9) (offset hp (by decide : 17 ≤ 32))
    q.live (by rw [vp']; exact site.tag)
  refine ⟨t,((p.join q).join z).mono ?_ ?_,by rw [tm,vm]; exact out,by rw [tp,vp']⟩
  · intro i hi
    simp only [fetchReads,Finset.mem_union,Finset.mem_singleton,Finset.mem_insert] at hi ⊢
    tauto
  · simp

def selectLog (d : ℕ) (r : Request) : Log := headLog d r ++ [none]
def selectReads (d : ℕ) := fetchReads d ∪ {24}

/-- A nonzero tag is direct precisely when its predecessor vanishes. -/
theorem Head.select (h : Head d k r s.mem) (hp : s.pc.size ≤ B) (hd : d.size ≤ B)
    (hk : (k+1).size ≤ B) (pos : 0 < r.kind) (ht : r.kind ≤ 2)
    (hx : r.x.size ≤ B) (hy : r.y.size ≤ B)
    (live : s.halted = false) (site : Layout P s.pc e) :
    ∃ t, Paid P s t B (selectLog d r) (selectReads d) fetchWrites ∧ Loaded d k r t.mem ∧
      t.pc = if 0 < r.kind-1 then s.pc+24 else s.pc+18 := by
  obtain ⟨a,p,out,ap⟩ := h.fetch hp hd hk ht hx hy live site
  rw [ite_eq_left pos] at ap
  have val : a.mem 24 = ((r.kind-1:ℕ):ℤ) := by rw [out.test]; omega
  have small : (r.kind-1).size ≤ 1 := Nat.size_le.mpr (by omega)
  obtain ⟨t,q,tm,tp⟩ := Paid.jump (by decide : 24 < 256) val
    (by omega : (r.kind-1).size ≤ B+9) (offset hp (by decide : 24 ≤ 32))
    p.live (by rw [ap]; exact site.test)
  have joined := p.join q
  rw [Finset.union_empty] at joined
  exact ⟨t,joined,tm.symm ▸ out,by rw [tp,ap]⟩

theorem fetch_high {m v : Memory} (fr : SameOutside fetchWrites m v) :
    ∀ i, 257 ≤ i → v i = m i := by
  intro i hi
  exact fr i (by simp [fetchWrites]; omega)

#print axioms doneBits
#print axioms done
#print axioms Head.fetch
#print axioms Head.select
#print axioms Checked.depart

end CVPRelease.NextTurn
