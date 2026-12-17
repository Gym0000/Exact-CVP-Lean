import ExactCVP.ReleaseSpineRAM
import ExactCVP.ReleaseSpineRise
import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseDownStartLink
import ExactCVP.ReleaseDownStartFullCut

/-!
# Original list-call adapters

* `program pc` performs nine setup instructions and falls through to the
  unchanged `SpineRAM.program (pc+9)`. The combined fragment has length 239.
  `release` uses the signed pair in 171–172 and the canonical data of any
  independent current basis. `placed` also permits a nonminimal common scale.
* The witness `Placed` retains the exact intermediate state. Its `output`,
  `prices`, `prefix_frame`, `prefix_metadata` and `instruction_count` all
  concern the same execution. The final stop bit witnesses `Output.tight`.
* `exitProgram pc` has length 22. `signed_exit` needs only the cursor and a
  live placement. `exit_original` and `exit` give the typed list handoff.
  `Restored.of_result` and `Placed.sources` connect the two interfaces
  without imposing an implementation of the intervening traversal.
* Check files in order with suffixes Setup, Path, Endpoint, Prices,
  ExitCode, ExitPlaced, Layer, Link, Fixture, Tests, FullCut, then this file.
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

/-- The live entrance after saving a fourteen-word descriptor. The bound
uses the binary length of the code limit, cache base and incoming cursor.
The actual record count determines both the write interval and the least
clean frontier. All old high words are retained, including signed fields. -/
theorem release {B : Basis m n} {ds : List ℤ}
    (ind : LinearIndependent ℚ B.col) (hn : 0 < n)
    (high : 279 ≤ d) (colsHigh : 265 ≤ g) (colsEnd : g+(n+1)*m ≤ d)
    (cacheHigh : 265 ≤ a) (cacheEnd : a+CacheRAM.cells n ≤ d)
    (cursor : entry.mem 113 = (d : ℤ)) (desc : entry.mem 148 = ((d-14 : ℕ) : ℤ))
    (ambient : entry.mem 160 = (m : ℤ)) (rank : entry.mem 161 = (n : ℤ))
    (cols : entry.mem 162 = (g : ℤ)) (scale : entry.mem 163 = Twice.inputDen B t)
    (positive : 0 < (entry.mem 171 : ℚ) / entry.mem 172)
    (base : entry.mem 188 = (a : ℤ))
    (packed : GramRAM.Packed entry.mem g (GramScale.columns B t) (GramScale.rhs B t))
    (resident : CacheRAM.Materialized a (LevelReuse.prepare B t) entry.mem)
    (len : ds.length = 14) (saved : WordsAt entry.mem (d-14) ds)
    (clean : Guest.Clean d entry.mem) (live : entry.halted = false)
    (site : At P entry.pc (program entry.pc)) :
    let p : Fraction := ⟨entry.mem 171,entry.mem 172⟩
    let s := (entry.mem 171 : ℚ) / entry.mem 172
    let sq := gsLengthSq B
    let C := LevelReuse.prepare B t
    let fs := plan sq s n
    let k := fuel sq s C p
    let E := writes d fs.length
    let L := entry.pc+239
    let F := inputBits C p
    let X := GramScale.columns B t
    let y := GramScale.rhs B t
    let D := Twice.inputDen B t
    Runs (window a d C p) text entry.mem (steps n F) E (Output X y D g a d sq s p entry.mem) ∧
    PrefixIn text entry.mem k E ∧
    ∃ mid z, Placed X y D g a d sq s p P entry mid z L ∧
      run P 9 entry = PMF.pure mid ∧ mid.pc = entry.pc+9 ∧
      Installed m n g D a d C p mid.mem ∧ SpineRAM.Placed a d sq s C p P mid z L ∧
      run P k entry = PMF.pure z ∧ z.pc = L ∧ z.halted = false ∧
      Local P entry z (cost a d n F L) ∧ k ≤ steps n F ∧
      z.time ≤ entry.time + cost a d n F L ∧
      SpineRAM.Metered P entry z k (SpineRAM.address a d n L) (wordBound a d n F L) E ∧
      WritePrefix P entry k E ∧ SameOutside E entry.mem z.mem ∧
      Metadata m n g D d a z.mem ∧ z.mem 257 = entry.mem 257 ∧
      (∀ r, 265 ≤ r → r < d → z.mem r = entry.mem r) ∧ WordsAt z.mem (d-14) ds ∧
      GramRAM.Packed z.mem g X y ∧ CacheRAM.Materialized a C z.mem ∧
      z.mem 205 = (n : ℤ) ∧ z.mem 217 = ((d+6*fs.length : ℕ) : ℤ) ∧
      z.mem 218 = (fs.length : ℤ) ∧ 0 < fs.length ∧ fs.length ≤ n+1 ∧
      SpineRise.Ready d p fs fs.length z.mem ∧ SpineRAM.readPlan n z.mem = fs ∧
      SpineRAM.readBackwards n z.mem = fs.reverse ∧
      Guest.Clean (d+6*fs.length) z.mem ∧ z.mem (d+6*fs.length-1) = 1 ∧
      (∀ q, Guest.Clean q z.mem ↔ d+6*fs.length ≤ q) ∧
      ∀ j ≤ SpineRAM.fuel sq s C p, ∀ e ∈ (run P (9+j) entry).support,
        Metadata m n g D d a e.mem ∧ WordsAt e.mem (d-14) ds := by
  intro p s sq C fs k E L F X y D
  have x : Original B t g a d p entry.mem :=
    ⟨⟨high,colsHigh,colsEnd,cacheHigh,cacheEnd⟩,hn,cursor,desc,ambient,rank,cols,scale,
      rfl,rfl,base,packed,resident,clean⟩
  obtain ⟨runs,pre,mid,z,h,go,pc,on,paid,wr,fr,out,mat,bound,time⟩ :=
    original ind positive rfl x live site
  have count := Spine.length_plan sq s n
  refine ⟨runs,pre,mid,z,h,h.start.run_eq,h.start.next,h.installed,h.down,go,pc,on,
    paid,bound,time,h.prices,wr,fr,out.metadata,out.guard,
    fun r lo hi => out.saved r (by omega) hi,out.saved.descriptor high len saved,
    out.packed,mat,out.spine.rank,out.spine.cursor,out.spine.count,count.1,count.2,
    out.ready,out.forward,out.backward,out.clean,out.last,out.tight,?_⟩
  intro j hj e he
  have atStep := h.prefix_frame (Nat.add_le_add_left hj 9) he
  exact ⟨h.prefix_metadata hj he,atStep.2.1.descriptor high len saved⟩

/-- Paid exit using only the restored register interface and resident arrays.
Here `b` and `c` are the actual split and cap parameter of the descriptor.
Register 169 and all unneeded record words are unconstrained and preserved. -/
theorem exit {B : Basis m n} {b c f ch i k : ℕ} {xs : List (Coeff (n-k))}
    (md : Metadata m n g (Twice.inputDen B t) d a entry.mem)
    (frontier : entry.mem 164 = (f : ℤ)) (child : entry.mem 167 = (ch : ℤ))
    (count : entry.mem 168 = (xs.length : ℤ)) (idx : entry.mem 173 = (i : ℤ))
    (cut : entry.mem 174 = (k : ℤ)) (cursor : entry.mem 217 = (d : ℤ))
    (lay : Layout m n g a d) (le : d ≤ f) (hn : 0 < n) (hb : 15*b ≤ n) (hk : k ≤ n)
    (lo : 256 < ch) (hi : ch+xs.length*(n-k) ≤ f)
    (split : entry.mem (d-14+7) = (b : ℤ)) (cap : entry.mem (d-14+8) = (c : ℤ))
    (packed : GramRAM.Packed entry.mem g (GramScale.columns B t) (GramScale.rhs B t))
    (resident : CacheRAM.Materialized a (LevelReuse.prepare B t) entry.mem)
    (table : Edge.TableAt entry.mem ch xs.get) (clean : Guest.Clean f entry.mem)
    (live : entry.halted = false) (site : At P entry.pc (exitProgram entry.pc)) :
    let p : Fraction := ⟨entry.mem 171,entry.mem 172⟩
    let x := ForestArgs.listArgs n b c i f
    let D := Twice.inputDen B t
    let w := layerWidth n i f g a b c D
    let L := entry.pc+22
    Runs (exitWindow d w) exitText entry.mem 22 exitWrites
      (fun v => ExitWords d entry.mem v ∧ ForestArgs.Input x v) ∧
    PrefixIn exitText entry.mem 22 exitWrites ∧
    ∃ z, ExitPlaced d P entry z L ∧ run P 22 entry = PMF.pure z ∧ z.pc = L ∧
      z.halted = false ∧ Local P entry z (exitCost d w L) ∧ z.time ≤ entry.time + exitCost d w L ∧
      WritePrefix P entry 22 exitWrites ∧ SameOutside exitWrites entry.mem z.mem ∧
      (∀ r, 160 ≤ r → r ≤ 179 → z.mem r = entry.mem r) ∧
      (∀ r, 257 ≤ r → z.mem r = entry.mem r) ∧
      z.mem 148 = ((d-14 : ℕ) : ℤ) ∧ z.mem 180 = (g : ℤ) ∧ z.mem 181 = D ∧ z.mem 184 = (a : ℤ) ∧
      CacheRAM.Materialized a (LevelReuse.prepare B t) z.mem ∧
      ForestArgs.Input x z.mem ∧ LayerTables.Context x p a xs.length m k ∧
      LayerScale.Feed x (GramScale.columns B t) (GramScale.rhs B t) D g ch k xs p z := by
  intro p x D w L
  have restored : Restored m n g D d a f ch xs.length i k p entry.mem :=
    ⟨md,frontier,child,count,rfl,rfl,idx,cut,cursor⟩
  have src : Sources (GramScale.columns B t) (GramScale.rhs B t) D g a d b c f ch k xs entry.mem :=
    ⟨lay,le,hn,hb,hk,lo,hi,⟨split,cap⟩,packed,resident,table,clean⟩
  obtain ⟨runs,pre,ctx,z,h,go,pc,paid,wr,fr,keep,desc,addr,mat,args,feed⟩ :=
    exit_original (A:=B) (t:=t) restored src live site
  exact ⟨runs,pre,z,h,go,pc,h.exec.live,paid,paid.time,wr,fr,keep,
    fun r hr => h.keep r (by omega),desc,feed.cols,feed.scale,addr,mat,args,ctx,feed⟩

#print axioms setup
#print axioms text
#print axioms program
#print axioms SpineRAM.program
#print axioms exitText
#print axioms exitProgram
#print axioms program_length
#print axioms exit_length
#print axioms Placed.prices
#print axioms Placed.prefix_frame
#print axioms Placed.instruction_count
#print axioms Output.tight
#print axioms original
#print axioms release
#print axioms signed_exit
#print axioms ExitPlaced.load
#print axioms Restored.of_result
#print axioms Placed.sources
#print axioms exit_original
#print axioms exit
#print axioms Tests.canonical
#print axioms Tests.immediate
#print axioms Tests.longest
#print axioms Tests.signed
#print axioms Tests.full_cut
end CVPRelease.DownStart
