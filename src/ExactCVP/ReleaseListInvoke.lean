import ExactCVP.ReleaseListCall
import ExactCVP.ReleaseListHeaders

/-! # Install a public list header from the actual direct or shifted query -/
namespace CVPRelease.ListInvoke
open LinftySVP.Algorithm (State Memory Program)
open ListHeaders (Args Variant View Input Resident Valid Delivered)
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open RootReturn (Data Kept)
open Edge (TableAt)

variable {m n : ℕ} {a : Args} {d : View} {v : Variant}
    {B : Basis m n} {t₀ t : Fin m → ℚ} {s u z : State} {P : Program}

def request (a : Args) (d : View) (B : Basis m n) (t : Fin m → ℚ) (s : Memory) : Data m n :=
  ⟨B,t,MoveStream.read s n a.moves a.K,a.p,d.matrix,d.target,a.moves,a.split,a.a,a.x,a.y,a.b,a.q⟩

structure Layout (a : Args) (d : View) (B : Basis m n) : Prop where
  fields : 258 ≤ a.p
  matrix : 258 ≤ d.matrix
  target : 258 ≤ d.target
  columns : 265 ≤ d.columns
  cache : 265 ≤ a.cache
  moves : 257 ≤ a.moves
  fieldsEnd : a.p + (Spec.basisFields B).length ≤ a.F
  matrixEnd : d.matrix + m*n ≤ a.F
  targetEnd : d.target + m ≤ a.F
  movesEnd : a.moves + a.K*n ≤ a.F
  columnsEnd : d.columns + (n+1)*m ≤ a.F
  cacheEnd : a.cache + CacheRAM.cells n ≤ a.F

structure Start (v : Variant) (a : Args) (d : View) (B : Basis m n)
    (t₀ t : Fin m → ℚ) (s : State) : Prop where
  input : Input v m n a d s.mem
  data : Resident a d B t₀ t s.mem
  valid : Valid v a
  layout : Layout a d B
  full : LinearIndependent ℚ B.col
  rank : 0 < n
  split : 15*a.split ≤ n
  clean : Guest.Clean a.F s.mem
  live : s.halted = false

theorem entered (h : Start v a d B t₀ t s) (r : Delivered v m n a d B t₀ t P s u) :
    ListSpine.Entry (request a d B t s.mem) a.F d.columns a.cache u := by
  have info := r.published
  have data := info.data
  have e := h.layout
  have scale : u.mem 163 = (Twice.inputDen B t:ℤ) := by rw [Twice.inputDen_eq];exact data.scale
  have count : u.mem 184 = ((MoveStream.read s.mem n a.moves a.K).length:ℤ) :=
    info.moveCount.trans (congrArg (fun cs : List (Coeff n) => (cs.length:ℤ)) r.moves)
  have fields := data.fields
  have matrix := data.matrix
  have target := data.target
  have packed := data.packed
  have cache := data.cache
  have moves := info.moveData
  rw [info.wire,Int.toNat_natCast] at fields
  rw [info.matrix,Int.toNat_natCast] at matrix
  rw [info.target,Int.toNat_natCast] at target
  rw [info.columns,Int.toNat_natCast] at packed
  rw [info.cache,Int.toNat_natCast] at cache
  rw [info.moves,Int.toNat_natCast,r.moves] at moves
  refine ⟨⟨⟨e.fields,e.matrix,e.target,e.moves,e.fieldsEnd,e.matrixEnd,e.targetEnd,?_,fields,
    matrix,target,moves,⟨h.valid.x,h.valid.y⟩,h.valid.q⟩,?_,info.free,
    r.kept.clean h.clean,r.live⟩,h.full,h.rank,h.split,⟨e.columns,e.columnsEnd⟩,e.cache,
    e.cacheEnd,info.columns,scale,info.cache,packed,cache⟩
  · change a.moves + (MoveStream.read s.mem n a.moves a.K).length*n ≤ a.F
    rw [MoveStream.read_length];exact e.movesEnd
  · simp only [Spill.snapshot,RootReturn.sources,List.map_cons,List.map_nil,RootReturn.Data.words,
      request,List.cons.injEq,and_true]
    exact ⟨info.rows,info.cols,info.wire,info.matrix,info.target,info.moves,count,
      info.split,info.exponent,info.x,info.y,data.multiplier,info.b,info.q⟩

theorem load (h : Start v a d B t₀ t s) (site : Guest.Placed P s.pc (ListHeaders.code v s.pc)) :
    ∃ u, Local P s u (ListHeaders.price v m n a d s.pc) ∧
      u.pc = s.pc + ListHeaders.ticks v ∧ Kept a.F s.mem u.mem ∧
      ListSpine.Entry (request a d B t s.mem) a.F d.columns a.cache u := by
  obtain ⟨u,r⟩ := ListHeaders.deliver h.input h.data h.layout.moves h.valid h.clean h.live site
  exact ⟨u,r.local_run,r.pc.trans (congrArg (s.pc+·) (ListHeaders.text_size v)),r.kept.before,entered h r⟩

#print axioms request
#print axioms entered
#print axioms load
end CVPRelease.ListInvoke
