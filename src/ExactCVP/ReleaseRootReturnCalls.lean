import ExactCVP.ReleaseRootReturnPrepare

/-! # Live list exit and optional cold selection in the caller's image -/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)

variable {m n H B F : ℕ} {D : Data m n} {raw : List (Coeff n)}
    {P : Program} {s z u : State} {v a : Memory}
variable {l e : State}

def hot (pc : ℕ) := reload ++ ListFuel.program (pc+46)
def cold (pc : ℕ) := reload ++ DirectPick.cold (pc+46)

theorem hot_length (pc : ℕ) : (hot pc).length = 836 := by
  rw [hot,List.length_append,lengths.2,ListFuel.length]

theorem cold_length (pc : ℕ) : (cold pc).length = 986 := by
  rw [cold,List.length_append,lengths.2,DirectPick.cold_length]

namespace Data
variable (D : Data m n) (B F : ℕ) (raw : List (Coeff n))

noncomputable def out := DirectPick.output D.A D.t D.us raw D.a D.d D.x D.y D.b D.q
noncomputable def answer :=
  CleanList.solve D.A D.t ((D.x:ℚ)/D.y) ((D.b:ℚ)/D.q) D.d D.a D.us raw
def site := DirectPick.returned (D.plan B F) D.A D.t D.us raw D.a D.d D.x D.y D.b D.q
def digits := DirectPick.digits (D.plan B F) D.A D.t D.us raw D.d D.x D.y

def listFee := ListFuel.price (D.plan B F) D.A D.t D.us raw D.fields D.a D.d D.x D.y D.b D.q
def coldFee := DirectPick.coldBudget (D.plan B F) D.A D.t D.us raw D.fields D.a D.d D.x D.y D.b D.q

def hotCost (H pc : ℕ) := fee H (D.loadWidth B raw.length F) + D.listFee B F raw (pc+46)
def coldCost (H pc : ℕ) := fee H (D.loadWidth B raw.length F) + D.coldFee B F raw (pc+46)

end Data

/-- State u is the real ListFuel entry. State z can be used immediately
as a counted, ordered table, even when the count is zero. -/
structure Hot (D : Data m n) (H B F : ℕ) (raw : List (Coeff n))
    (P : Program) (s u z : State) : Prop where
  adapter : Prepared D H B F raw P s u
  listRun : Local P u z (D.listFee B F raw u.pc)
  next : z.pc = u.pc+790
  original : DirectPick.Original (D.plan B F) u.mem z.mem
  result : DirectPick.ListExit (D.site B F raw) (D.out raw) z.mem

theorem hot_execute (h : Back D H B F raw s) (pl : Guest.Placed P s.pc (hot s.pc)) :
    ∃ u z, Hot D H B F raw P s u z := by
  unfold hot at pl
  obtain ⟨u,prep⟩ := prepare h (Compile.placed_left pl)
  have last := Compile.placed_right pl
  rw [lengths.2,← prep.paid.next] at last
  obtain ⟨z,runZ,pc,bank,out⟩ := DirectPick.list_execute prep.start last
  exact ⟨u,z,prep,runZ,pc,bank,out⟩

namespace Hot
variable (h : Hot D H B F raw P s u z)
include h

theorem paid : Local P s z (D.hotCost B F raw H s.pc) := by
  have act := h.listRun
  rw [h.adapter.paid.next] at act
  exact h.adapter.paid.localRun.join act

theorem pc : z.pc = s.pc+836 := by rw [h.next,h.adapter.paid.next]

theorem high : Kept F s.mem z.mem := by
  apply h.adapter.frame.seq _ le_rfl
  intro i lo hi
  by_cases eq : i = 257
  · rw [eq,h.original.gap]
  · exact h.original.high i (by omega) hi

theorem bank (i : ℕ) (lo : 140 ≤ i) (hi : i ≤ 199) : z.mem i = s.mem i :=
  (h.original.bank i (.inr ⟨lo,hi⟩)).trans
    (h.adapter.paid.cert.frame i (by rw [mem_load]; omega))

theorem stored : Stored D H z.mem :=
  h.adapter.back.stored.keep h.high h.adapter.back.high (h.bank 148 (by decide) (by decide))

theorem physical :
    let xs := D.out (AppendRoots.readback n s.mem)
    let d := D.site B F raw
    z.halted = false ∧ z.mem 41 = (xs.length:ℤ) ∧ z.mem 218 = (d.rows:ℤ) ∧
    z.mem 248 = (d.free:ℤ) ∧ Edge.TableAt z.mem (z.mem 218).toNat xs.get ∧
    TrimRAM.readRows n z.mem = xs ∧ Guest.Clean (z.mem 248).toNat z.mem ∧
    z.mem 257 = s.mem 257 := by
  rw [h.adapter.back.read]
  have r := h.result
  have base := h.adapter.back.stored.inputs.high
  have top := h.adapter.back.high
  refine ⟨h.paid.live,r.count,r.source,r.free,?_,r.decoded,?_,h.high.gap (by omega)⟩
  · rw [r.source,Int.toNat_natCast]
    exact r.rows
  · rw [r.free,Int.toNat_natCast]
    exact r.tail

end Hot

/-- u is the entry into DirectPick.cold, l is the hot list exit, e
is the picker entry immediately after the refresh, and z is the result. -/
structure Cold (D : Data m n) (H B F : ℕ) (raw : List (Coeff n))
    (P : Program) (s u l e z : State) : Prop where
  adapter : Prepared D H B F raw P s u
  chain : DirectPick.Chain (D.plan B F) (D.site B F raw) D.A D.t (D.out raw)
    (D.digits B F raw) (D.listFee B F raw u.pc) 5 P u l e z
  caller : Local P u z (D.coldFee B F raw u.pc)
  next : z.pc = u.pc+940

theorem cold_execute (h : Back D H B F raw s) (pl : Guest.Placed P s.pc (cold s.pc)) :
    ∃ u l e z, Cold D H B F raw P s u l e z := by
  unfold cold at pl
  obtain ⟨u,prep⟩ := prepare h (Compile.placed_left pl)
  have last := Compile.placed_right pl
  rw [lengths.2,← prep.paid.next] at last
  obtain ⟨l,e,z,chain,act,pc⟩ := DirectPick.cold_execute prep.start last
  exact ⟨u,l,e,z,prep,chain,DirectPick.local_mono act
    (DirectPick.cold_bound (D.plan B F) D.A D.t D.us raw D.fields D.a D.d D.x D.y D.b D.q u.pc),pc⟩

namespace Cold
variable (h : Cold D H B F raw P s u l e z)
include h

theorem list : Hot D H B F raw P s u l :=
  ⟨h.adapter,h.chain.first,h.chain.listPC,h.chain.original,h.chain.returnedList⟩

theorem paid : Local P s z (D.coldCost B F raw H s.pc) := by
  have act := h.caller
  rw [h.adapter.paid.next] at act
  exact h.adapter.paid.localRun.join act

theorem pc : z.pc = s.pc+986 := by rw [h.next,h.adapter.paid.next]

theorem high : Kept F s.mem z.mem :=
  h.list.high.seq (B:=(D.site B F raw).free) h.chain.preserved.1 h.chain.later

theorem bank (i : ℕ) (lo : 140 ≤ i) (hi : i ≤ 199) (except : i < 165 ∨ 168 < i) :
    z.mem i = s.mem i :=
  (h.chain.preserved.2.2.2.1 i lo hi (.inr except)).trans
    (h.adapter.paid.cert.frame i (by rw [mem_load]; omega))

theorem stored : Stored D H z.mem :=
  h.adapter.back.stored.keep h.high h.adapter.back.high
    (h.bank 148 (by decide) (by decide) (by decide))

theorem physical :
    z.halted = false ∧ z.mem 215 = l.mem 41 ∧ z.mem 218 = l.mem 218 ∧ z.mem 248 = l.mem 248 ∧
    Edge.RowAt z.mem (z.mem 217).toNat (D.answer (AppendRoots.readback n s.mem)) ∧
    z.mem 225 = z.mem 217 + n ∧ Guest.Clean (z.mem 225).toNat z.mem ∧
    z.mem 257 = s.mem 257 ∧
    ((D.out raw).length = 0 → Edge.RowAt z.mem (z.mem 217).toNat (0 : Coeff n)) := by
  obtain ⟨count,rows,free,row,ptr,tail⟩ := h.chain.physical
  rw [h.list.result.decoded,Data.out,DirectPick.choose_output] at row
  rw [h.adapter.back.read]
  have base := h.adapter.back.stored.inputs.high
  have top := h.adapter.back.high
  exact ⟨h.paid.live,count,rows,free,row,ptr,tail,h.high.gap (by omega),
    fun empty => (h.chain.pick.result.empty empty).1⟩

theorem path :
    ∃ j ≤ D.listFee B F raw (s.pc+46), run P (46+j) s = PMF.pure l ∧
      run P (46+(j+5)) s = PMF.pure e ∧
      run P (46+(j+5+DirectPick.ticks (D.out raw).length m n)) s = PMF.pure z := by
  obtain ⟨j,le,a,b,c⟩ := h.chain.path
  rw [h.adapter.paid.next] at le
  exact ⟨j,le,(h.adapter.paid.resume _).trans a,(h.adapter.paid.resume _).trans b,
    (h.adapter.paid.resume _).trans c⟩

end Cold

#print axioms hot
#print axioms cold
#print axioms hot_execute
#print axioms Hot.physical
#print axioms cold_execute
#print axioms Cold.physical
#print axioms Cold.path

end CVPRelease.RootReturn
