import ExactCVP.ReleaseOrientAddress
import ExactCVP.ReleaseOrientWidth
import ExactCVP.ReleaseOrient

/-!
# A paid search given the two lists, with one external triangle program

The row law and the clock hold on arbitrary resident lists. The geometric
premises are required only for the lower bound on success.
-/
namespace CVPRelease.OrientLink
open LinftySVP.Algorithm (Program State WellFormed)
open OrientFork (Request Raw Caps)
open OrientSwitch (High Call)
open CVPRelease.Flow (Exit)
open FlagImage (Stage)
open CVP.Parameters (Schedule Fits cold hot table)
open Spec (Coeff Nearest)
open GDD.Prob (eventProb)

variable {m n : ℕ}

def limit (r : Request m n) :=
  max r.ceiling (OrderPair.cap (data r) (width r)+n)

def price (r : Request m n) (P Z : Program) (K pc : ℕ) :=
  OrientSwitch.charge r r.inputBits (OrientSwitch.exitPC (slot Z) pc)
    (bound r P Z K (OrientSwitch.densePC pc))

structure Return (r : Request m n) (Z : Program) (s : State) (x : Coeff n) (y : State) : Prop where
  pc : y.pc = s.pc + (7047+32*Z.length)
  live : y.halted = false
  wf : WellFormed y
  frame : OrientSwitch.Frame r.F s.mem y.mem
  raw : Raw r y.mem
  ptr : 265 ≤ (y.mem 217).toNat
  low : r.F ≤ (y.mem 225).toNat
  high : (y.mem 225).toNat ≤ limit r
  room : (y.mem 217).toNat+n ≤ (y.mem 225).toNat
  row : Edge.RowAt y.mem (y.mem 217).toNat x
  fit : Edge.Fits (r.inputBits+1+2) x
  clean : Guest.Clean (y.mem 225).toNat y.mem

variable {r : Request m n} {P Z : Program} {s z : State} {T : ℕ → ℕ}
    {K : ℕ} {ρ δ : ℝ} {μ : PMF (Exit (Coeff n))}

theorem cursor (call : Call r (slot Z) r.inputBits (OrientSwitch.exitPC (slot Z) s.pc)
    (bound r P Z K (OrientSwitch.densePC s.pc)) Z T P s z μ)
    (e : Exit (Coeff n)) (he : e ∈ μ.support) :
    (e.state.mem 225).toNat ≤ limit r := by
  rcases le_or_gt r.count r.cutoff with small|big
  · obtain ⟨y,out,eq⟩ := call.sparse small
    rw [eq,PMF.mem_support_pure_iff] at he
    subst e
    change (y.mem 225).toNat ≤ _
    rw [out.result.ptrs.tail,Int.toNat_natCast]
    apply le_trans _ (le_max_left ..)
    unfold Request.stop Request.ceiling
    gcongr
  · obtain ⟨_,ν,_,g,paths,eq⟩ := call.dense big
    rw [eq] at he
    obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff ..).mp he
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    obtain ⟨p,_,le,_,out,_⟩ := (paths v hv).packet
    change ((g v).state.mem 225).toNat ≤ _
    rw [out.out.tail,Int.toNat_natCast]
    exact (Nat.add_le_add_right le n).trans (le_max_right ..)

theorem search (fit : Fits r.c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (a : Raw r s.mem) (hi : High r) (clean : Guest.Clean r.F s.mem)
    (live : s.halted = false) (put : Guest.Placed P s.pc (program s.pc Z)) :
    ∃ μ, Stage P s (price r P Z K s.pc)
      (Orient.law r.c r.B r.t r.w r.xs r.ys Z T) (Return r Z s) μ ∧
      μ.map (fun e => OrientFork.read n e.state.mem) = Orient.law r.c r.B r.t r.w r.xs r.ys Z T := by
  obtain ⟨z,μ,run,owned⟩ := routed fit calls rate a hi clean live put
  have stage := run.uniform
  refine ⟨μ,⟨stage.segment,stage.law,?_⟩,run.read_law⟩
  intro e he
  obtain ⟨out,time⟩ := stage.post e he
  obtain ⟨_,_,_,ge,room,row,fresh⟩ := out.resident.endpoints
  have mem : e.value ∈ (Orient.law r.c r.B r.t r.w r.xs r.ys Z T).support := by
    rw [← stage.law]
    exact (PMF.mem_support_map_iff ..).mpr ⟨e,he,rfl⟩
  have loc := out.pc.trans (OrientSwitch.exit_eq ..)
  rw [← program,length] at loc
  exact ⟨⟨loc,out.live,run.wellFormed e he,out.kept,out.raw,owned e he,ge,cursor run e he,room,row,
    OrientWidth.law_bits (Nat.succ_pos _) (fun _ h i => Nat.le_succ_of_le (r.fits.left _ h i))
      (fun _ h i => Nat.le_succ_of_le (r.fits.right _ h i)) mem,fresh⟩,time⟩

open CVP ActualTags CVP.ParityMass CVP.FixedMoves CVP.ListCard

theorem success (fit : Fits r.c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (a : Raw r s.mem) (hi : High r) (clean : Guest.Clean r.F s.mem)
    (live : s.halted = false) (put : Guest.Placed P s.pc (program s.pc Z))
    {u : ℚ} {v : ℝ} {p : groupOf r.B} (large : CVP.Parameters.Large r.c n)
    (ind : LinearIndependent ℚ r.B.col) (pos : 0 < u)
    (adm : Grid.Admissible (groupOf r.B) (cold r.c n) (Real.sqrt (u : ℝ)))
    (goal : ‖origin r.t + (p : Ambient m)‖ ^ 2 = offset (groupOf r.B) (origin r.t))
    (usable : Usable r.B r.t p (tolerance r.c n u) v r.w)
    (gx : Lists.Good r.B (queries r.B r.t r.w).1 (tolerance r.c n u) (hot r.c n) (table n) r.xs)
    (gy : Lists.Good r.B (queries r.B r.t r.w).2 (tolerance r.c n u) (hot r.c n) (table n) r.ys) :
    ∃ μ, Stage P s (price r P Z K s.pc)
      (Orient.law r.c r.B r.t r.w r.xs r.ys Z T) (Return r Z s) μ ∧
      7/24 ≤ eventProb (μ.map fun e => OrientFork.read n e.state.mem) {x | Nearest r.B r.t x} := by
  obtain ⟨μ,run,eq⟩ := search fit calls rate a hi clean live put
  refine ⟨μ,run,?_⟩
  rw [eq]
  exact Orient.success fit large ind pos adm goal usable gx gy calls

theorem uniform {c : Schedule} (fit : Fits c ρ δ) (tri : Spec.Triangle Z δ) :
    ∃ T K, 0 < (K:ℕ) ∧ Signed.Calls Z T ∧
    (∀ N : ℕ, 2 ≤ N → ((T N:ℕ) : ℝ) ≤ K * (N : ℝ) ^ (3 - δ)) ∧
    ∀ {m n : ℕ} {r : Request m n} {P : Program} {s : State},
      r.c = c → Raw r s.mem → High r → Guest.Clean r.F s.mem → s.halted = false →
      Guest.Placed P s.pc (program s.pc Z) →
      ∃ μ, Stage P s (price r P Z K s.pc)
        (Orient.law r.c r.B r.t r.w r.xs r.ys Z T) (Return r Z s) μ ∧
        μ.map (fun e => OrientFork.read n e.state.mem) = Orient.law r.c r.B r.t r.w r.xs r.ys Z T := by
  obtain ⟨T,K,positive,rate,calls⟩ := Signed.calls_of_triangle Z tri
  refine ⟨T,K,positive,calls,rate,?_⟩
  intro m n r P s eq a hi clean live put
  exact search (r:=r) (by rw [eq];exact fit) calls rate a hi clean live put

#print axioms cursor
#print axioms search
#print axioms success
#print axioms uniform
end CVPRelease.OrientLink
