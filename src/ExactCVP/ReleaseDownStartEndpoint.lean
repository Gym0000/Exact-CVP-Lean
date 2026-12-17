import ExactCVP.ReleaseDownStartPath

/-! # The exact high-water mark and live reverse-reader interface -/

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

/-- The terminal stop bit witnesses the least address with a clean suffix. -/
theorem stop_word (tr : Spine.Trace sq n (plan sq s n))
    (rows : SpineRAM.Stored v d p (plan sq s n)) :
    v (top d (plan sq s n).length - 1) = 1 := by
  let fs := plan sq s n
  let i := fs.length - 1
  have len : 0 < fs.length := (Spine.length_plan ..).1
  have hi : i < fs.length := by unfold i; omega
  obtain ⟨f,eq,_,_,stop⟩ := tr.terminal
  have name : fs[i] = f := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi, ← eq, List.getLast?_eq_getElem?]
  have word := rows i hi ⟨5, by rw [SpineRAM.record_length]; decide⟩
  change v (top d i + 5) = (if fs[i].result.variance.isSome then 0 else 1) at word
  change v (top d fs.length - 1) = _
  rw [show top d fs.length - 1 = top d i + 5 by unfold top i; omega,word,name,stop]
  rfl

/-- All conclusions refer to one memory. No numerical cap on the incoming
frontier or reservation of the maximal row count is needed. -/
structure Output (X : Data m n) (y : Column m) (D : ℤ)
    (g a d : ℕ) (sq : Fin n → ℚ) (s : ℚ) (p : Fraction) (u v : Memory) : Prop where
  metadata : Metadata m n g D d a v
  descriptor : v 148 = ((d-14 : ℕ) : ℤ)
  saved : Earlier d u v
  guard : v 257 = u 257
  packed : GramRAM.Packed v g X y
  spine : SpineRAM.Output a d sq s (cache D X y) p v
  ready : SpineRise.Ready d p (plan sq s n) (plan sq s n).length v
  schedule : SpineRise.Schedule sq p (plan sq s n) (SpineRise.fieldBudget (cache D X y) p)
  forward : SpineRAM.readPlan n v = plan sq s n
  backward : SpineRAM.readBackwards n v = (plan sq s n).reverse
  clean : Guest.Clean (top d (plan sq s n).length) v
  last : v (top d (plan sq s n).length-1) = 1

theorem Output.tight (h : Output X y D g a d sq s p u v) (q : ℕ) :
    Guest.Clean q v ↔ top d (plan sq s n).length ≤ q := by
  constructor
  · intro cl
    by_contra! lt
    have := cl _ (show q ≤ top d (plan sq s n).length-1 by omega)
    rw [h.last] at this
    contradiction
  · exact fun le r hr => h.clean r (le.trans hr)

theorem Output.live_cursor (h : Output X y D g a d sq s p u v) :
    v 205 = (n : ℤ) ∧ v 217 = ((d + 6*(v 218).toNat : ℕ) : ℤ) ∧
    0 < v 218 ∧ v 218 ≤ (n : ℤ)+1 ∧ Guest.Clean (v 217).toNat v ∧
    v ((v 217).toNat-1) = 1 := by
  rw [h.spine.cursor,h.spine.count,Int.toNat_natCast,Int.toNat_natCast]
  obtain ⟨lo,hi⟩ := Spine.length_plan sq s n
  exact ⟨h.spine.rank,rfl,by omega,by omega,h.clean,h.last⟩

namespace Placed
variable (h : Placed X y D g a d sq s p P entry mid z L)
include h

theorem output : Output X y D g a d sq s p entry.mem z.mem := by
  have out := h.down.proof.output
  have inRun : z ∈ (run P (fuel sq s (cache D X y) p) entry).support := by rw [h.path]; simp
  obtain ⟨fr,old,guard,cols,_,clean⟩ := h.prefix_frame le_rfl inRun
  have keep : z.mem 148 = entry.mem 148 := by
    apply fr
    have := h.input.layout.high
    rw [writes,Finset.mem_union,mem_setup,SpineRAM.mem_writes,SpineRAM.mem_bank,
      NextNorm.mem_writes]
    omega
  obtain ⟨forward,back⟩ := out.readback h.down.proof.chain h.down.value
  exact ⟨h.prefix_metadata le_rfl inRun,keep.trans h.input.descriptor,old,guard,cols,
    out,SpineRise.ready_of_output out,SpineRise.descent_schedule h.input.positive h.down,
    forward,back,clean,stop_word h.down.proof.chain out.rows⟩

theorem runs :
    Runs (window a d (cache D X y) p) text entry.mem (steps n (inputBits (cache D X y) p))
      (writes d (plan sq s n).length) (Output X y D g a d sq s p entry.mem) :=
  ⟨z.mem,_,h.trace.steps,h.count,h.output,h.trace.frame,h.trace.writes⟩

theorem instruction_count :
    let fs := plan sq s n
    let C := cache D X y
    fuel sq s C p = 9 + (NextNorm.fuel C 0 p (Pick.suffixData sq 0) s +
      (fs.tail.map fun f => NextNorm.fuel C f.start (NextNorm.pack f.variance)
        (f.data sq) f.variance).sum + 29*fs.length + 1) := by
  intro fs C
  rw [fuel,h.down.proof.instruction_count,ite_eq_right h.input.positive.ne']

/-- The caller can resume at the same endpoint for any remaining fuel. -/
theorem resume (r : ℕ) :
    run P (fuel sq s (cache D X y) p + r) entry = run P r z := by
  rw [LinftySVP.Algorithm.run_add,h.path,PMF.pure_bind]

end Placed

/-- Canonical integer columns and target of the current basis. -/
abbrev Original (A : Basis m n) (t : Fin m → ℚ) (g a d : ℕ) (p : Fraction) (u : Memory) :=
  Input (GramScale.columns A t) (GramScale.rhs A t) (Twice.inputDen A t) g a d p u

theorem canonical_cache (A : Basis m n) (t : Fin m → ℚ) :
    cache (Twice.inputDen A t) (GramScale.columns A t) (GramScale.rhs A t) =
      LevelReuse.prepare A t := rfl

theorem original (ind : LinearIndependent ℚ A.col) (pos : 0 < s)
    (val : (p.num : ℚ)/p.den = s) (x : Original A t g a d p entry.mem)
    (live : entry.halted = false) (site : At P entry.pc (program entry.pc)) :
    let sq := gsLengthSq A
    let C := LevelReuse.prepare A t
    let fs := plan sq s n
    let F := inputBits C p
    let k := fuel sq s C p
    let E := writes d fs.length
    let L := entry.pc+239
    let X := GramScale.columns A t
    let y := GramScale.rhs A t
    let D := Twice.inputDen A t
    Runs (window a d C p) text entry.mem (steps n F) E (Output X y D g a d sq s p entry.mem) ∧
    PrefixIn text entry.mem k E ∧
    ∃ mid z, Placed X y D g a d sq s p P entry mid z L ∧
      run P k entry = PMF.pure z ∧ z.pc = L ∧ z.halted = false ∧
      Local P entry z (cost a d n F L) ∧ WritePrefix P entry k E ∧
      SameOutside E entry.mem z.mem ∧ Output X y D g a d sq s p entry.mem z.mem ∧
      CacheRAM.Materialized a C z.mem ∧ k ≤ steps n F ∧ z.time ≤ entry.time + cost a d n F L := by
  intro sq C fs F k E L X y D
  obtain ⟨mid,z,h⟩ := placed (GramRebase.original A t) ind pos val x live site le_rfl
  exact ⟨h.runs,h.trace.writes,mid,z,h,h.path,h.next,h.down.awake,h.paid,h.stores,
    h.trace.frame,h.output,h.output.spine.cache,h.count,h.time⟩

#print axioms stop_word
#print axioms Output.tight
#print axioms Output.live_cursor
#print axioms Placed.output
#print axioms Placed.runs
#print axioms Placed.instruction_count
#print axioms original
end CVPRelease.DownStart
