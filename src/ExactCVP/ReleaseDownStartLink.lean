import ExactCVP.ReleaseDownStartLayer
import ExactCVP.ReleaseDownStartPrices

/-! # The original call on either side of the intervening traversal

These are interface lemmas. They do not execute any reverse step or forest.
The exit can also be called directly from the restored scalar equations.
-/

namespace CVPRelease.DownStart

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis Coeff)
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (inputBits)
open Spine (plan)
open SpineRAM (top)
open FlagImage (Local)

variable {m n a d g L j : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {sq : Fin n → ℚ} {entry mid z : State} {P : Program}

open SpineRise (Exec Path fetch fetchWrites)
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite

variable {i k f ch b c w : ℕ} {xs : List (Coeff (n-k))}

open ForestArgs (listArgs)
open SpineRise (ratio)

/-- Read the original record at ordinal zero. The search rank remains the
original rank even when a later row has the same start offset. -/
theorem restored_record {fs : List (Spine.Frame n)} {hz : 0 < fs.length}
    (sched : SpineRise.Schedule (gsLengthSq A) p fs w)
    (row : SpineRise.Result d p fs 0 hz u) :
    let choice := Projector.step A (ratio p) n
    u 217 = (d : ℤ) ∧ u 170 = 0 ∧ u 171 = p.num ∧ u 172 = p.den ∧
      u 173 = (choice.index : ℤ) ∧ u 174 = (choice.cut.val : ℤ) ∧
      u 175 = (if choice.variance.isSome then 0 else 1) ∧ u 176 = (n : ℤ) ∧
      SpineRise.Original u := by
  intro choice
  obtain ⟨ptr,_,off,num,den,cols,orig,_⟩ := row.original sched
  have eq : fs[0].result.index = choice.index ∧ fs[0].cut = choice.cut.val ∧
      fs[0].result.variance = choice.variance := by
    rw [sched.head hz,Spine.Frame.cut,Spine.initial_result]
    unfold choice Projector.step
    rw [show Projector.squares A = gsLengthSq A from funext (Projector.squares_eq A)]
    exact ⟨rfl,rfl,rfl⟩
  rw [row.loaded.index,row.loaded.cut,row.loaded.flag,eq.1,eq.2.1,eq.2.2]
  exact ⟨ptr,off,num,den,rfl,rfl,rfl,cols,orig⟩

theorem Restored.of_result {fs : List (Spine.Frame n)} {hz : 0 < fs.length} {N : ℕ}
    (sched : SpineRise.Schedule (gsLengthSq A) p fs w)
    (row : SpineRise.Result d p fs 0 hz u) (md : Metadata m n g D d a u)
    (frontier : u 164 = (f : ℤ)) (base : u 167 = (ch : ℤ)) (count : u 168 = (N : ℤ)) :
    let choice := Projector.step A (ratio p) n
    Restored m n g D d a f ch N choice.index choice.cut.val p u := by
  obtain ⟨ptr,_,num,den,idx,cut,_⟩ := restored_record sched row
  exact ⟨md,frontier,base,count,num,den,idx,cut,ptr⟩

/-- Only compatibility of the persistent data with the later state is
needed. The old descriptor pointer and window ports may have been destroyed. -/
theorem Placed.sources (h : Placed X y D g a d sq s p P entry mid z L)
    (fields : Fields d b c entry.mem) (split : 15*b ≤ n)
    (old : Earlier d z.mem u) (cut : k ≤ n) (frontier : d ≤ f)
    (high : 256 < ch) (last : ch+xs.length*(n-k) ≤ f)
    (child : Edge.TableAt u ch xs.get) (clean : Guest.Clean f u) :
    Sources X y D g a d b c f ch k xs u := by
  have lay := h.input.layout
  have out := h.output
  have mat := SpineRAM.cache_keep (v := u) out.spine.cache (fun r lo hi =>
    old r ((le_trans (by decide : 257 ≤ 265) lay.base).trans lo) (hi.trans_le lay.cacheEnd))
  exact ⟨lay,frontier,h.input.positive,split,cut,high,last,
    (fields.keep lay.high out.saved).keep lay.high old,
    old.packed (le_trans (by decide) lay.columns) lay.packedEnd out.packed,mat,child,clean⟩

/-- Exit for a current basis and canonical integer data. Only the needed
words of the original record are required. No hypothesis about the code
or history of the reverse traversal occurs in this contract. -/
theorem exit_original
    (h : Restored m n g (Twice.inputDen A t) d a f ch xs.length i k p entry.mem)
    (src : Sources (GramScale.columns A t) (GramScale.rhs A t) (Twice.inputDen A t)
      g a d b c f ch k xs entry.mem)
    (live : entry.halted = false) (here : At P entry.pc (exitProgram entry.pc)) :
    let x := listArgs n b c i f
    let D := Twice.inputDen A t
    let w := layerWidth n i f g a b c D
    let L := entry.pc + 22
    Runs (exitWindow d w) exitText entry.mem 22 exitWrites
      (fun v => ExitWords d entry.mem v ∧ ForestArgs.Input x v) ∧
    PrefixIn exitText entry.mem 22 exitWrites ∧ LayerTables.Context x p a xs.length m k ∧
    ∃ z, ExitPlaced d P entry z L ∧ run P 22 entry = PMF.pure z ∧ z.pc = L ∧
      Local P entry z (exitCost d w L) ∧ WritePrefix P entry 22 exitWrites ∧
      SameOutside exitWrites entry.mem z.mem ∧
      (∀ r, 160 ≤ r → r ≤ 179 → z.mem r = entry.mem r) ∧
      z.mem 148 = ((d-14 : ℕ) : ℤ) ∧ z.mem 184 = (a : ℤ) ∧
      CacheRAM.Materialized a (LevelReuse.prepare A t) z.mem ∧
      ForestArgs.Input x z.mem ∧
      LayerScale.Feed x (GramScale.columns A t) (GramScale.rhs A t) D g ch k xs p z := by
  intro x D w L
  obtain ⟨z,ex,handoff,runs,paid,pre,frame,pc,path⟩ := to_layer h src live here
  exact ⟨runs,pre,handoff.context,z,ex,path,pc,paid,ex.exec.stores,frame,
    fun r lo hi => ex.keep r (.inl ⟨lo,hi⟩),handoff.descriptor,handoff.address,
    handoff.cacheAt,handoff.args,handoff.feed⟩

#print axioms restored_record
#print axioms Restored.of_result
#print axioms Placed.sources
#print axioms exit_original
end CVPRelease.DownStart
