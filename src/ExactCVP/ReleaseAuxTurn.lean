import ExactCVP.ReleaseAuxRequest

/-! # The physically framed emission implements the erased loop transition -/
namespace CVPRelease.AuxRequest
open LinftySVP.Algorithm (State Memory Program)
open RiseLoop (Request Input Start free base)
open AuxEntry (Job Valid)
open GramCore (Data Column)
open FlagImage (Stage)
open SpineLaw (Table Rows erase)
open CVPRelease.Flow (Exit)

def body := AuxSeal.wrapped 0

theorem length : body.length = 5075 := AuxSeal.wrapped_length 0

variable {m n i unit : ℕ} {x : Input m n} {P : Program} {entry s v z : State}
    {xs : Table} {hi : i+1 < x.frames.length}
    {X : Data m n} {y : Column m} {pc : ℕ}

theorem flat {k F G R : ℕ} {ys : Rows k} (h : RiseFrame.Output F G R s.mem ys z.mem) :
    RiseLoop.Flat (erase ys) z.mem := by
  have count : (erase ys).length = ys.length := List.length_map _
  have p : base z.mem = R := by rw [base,h.base,Int.toNat_natCast]
  have q : free z.mem = G := by rw [free,h.next.free,Int.toNat_natCast]
  refine ⟨by rw [p];exact h.base,by rw [p];exact h.high,by rw [count];exact h.count,?_,?_⟩
  · rw [SpineLaw.flatten_erase,ForestArgs.rowWords_length,p,q];exact h.room
  · rw [SpineLaw.flatten_erase,p];exact (PeelRAM.words_iff ..).mpr h.cells

theorem returned {j : Job m n} {ok : Valid j} {ys : Rows j.cur.cols}
    (loc : s.pc = RiseLoop.slot pc)
    (run : AuxSeal.Wrapped ok (free s.mem) s ys z) :
    RiseLoop.Returned body pc s (erase ys) z ∧ 265 ≤ base z.mem ∧ free z.mem ≤ AuxSeal.last ok := by
  obtain ⟨G,R,cap,high,h⟩ := run.result
  have p : base z.mem = R := by rw [base,h.base,Int.toNat_natCast]
  have q : free z.mem = G := by rw [free,h.next.free,Int.toNat_natCast]
  refine ⟨⟨by rw [run.pc,loc,RiseLoop.back,length],run.live,?_,?_,h.saved.prior,flat h,
    by rw [q];exact h.next.free,by rw [q];have := h.grows;omega,
    by rw [q];exact h.next.clean⟩,by rw [p];exact high,q.le.trans cap⟩
  · rintro l (rfl|rfl|rfl)
    exacts [h.original,h.cursor,h.left]
  · intro l hl
    have cases : l = 160 ∨ l = 161 ∨ l = 162 ∨ l = 163 ∨ l = 165 ∨ l = 166 := by
      unfold RiseLoop.Protected at hl
      omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [h.height,h.rank,h.packed,h.denom,h.split,h.cap]

theorem execute (orig : Original x X y entry) (req : Request x P entry unit i hi xs s)
    (height : 265 ≤ base s.mem) (site : Guest.Placed P s.pc (AuxSeal.wrapped s.pc)) :
    let ok := (facts orig req height).1
    ∃ ν, Stage P s (AuxSeal.charge ok (free s.mem) P.length s) (x.emit i hi xs)
      (fun ys z => RiseLoop.Returned body entry.pc s ys z ∧
        265 ≤ base z.mem ∧ free z.mem ≤ AuxSeal.last ok) ν := by
  intro ok
  obtain ⟨μ,run,_⟩ := AuxSeal.wrap ok rfl (start orig req)
    (fun _ => input orig req height) req.live site
  refine ⟨_,run.segment.map erase,?_,?_⟩
  · exact (PMF.map_comp ..).trans ((PMF.map_comp Exit.value μ erase).symm.trans
      ((congrArg (PMF.map erase) run.law).trans (equation (X:=X) (y:=y) req)))
  · intro e he
    obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp he
    exact ⟨returned req.location (run.post a ha).1,(run.post a ha).2⟩

#print axioms body
#print axioms length
#print axioms flat
#print axioms returned
#print axioms execute
end CVPRelease.AuxRequest
