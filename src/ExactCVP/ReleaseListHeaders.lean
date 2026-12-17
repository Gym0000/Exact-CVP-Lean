import ExactCVP.ReleaseHotSetup
import ExactCVP.ReleaseListFuel
import ExactCVP.ReleaseGridInput
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseListHeadersHandoff
import ExactCVP.ReleaseListHeadersBoundary

/-!
# Charged headers before list construction

Build the files with stem ReleaseListHeaders in this order.

Code, Copy, Run, Placed, Read, Retain, Publish, Warm, Moves, Grid, Cost,
Load, Handoff, DirectTest, WarmTest, Empty, Boundary, then this file.

The selector in `text` and `code` is static. Each image starts by writing
zero to 20 and copying fourteen independent inputs. The direct image
finishes with four additions. Each warm image instead computes the
rectangle and slice lengths, advances the selected pointer and performs
one indirect load followed by one copy. Only the warm images use 21–23.

* `execution` gives the machine interface. `uniform` fixes the output
  memory before the choice of host. The prefix frame preserves every
  word from 189 onwards, including 257 and the entire clean tail.
* `release` publishes one common contract. `direct` uses the original
  query. `from_grid` obtains its scoring arrays from GridInput. The
  canonical columns and cache have their own input pointers. When the
  column array omits the target, `direct_columns` reads it from 182.
* `left` and `right` recover the original basis and the selected shifted
  query from HotSetup.Ready. `after_allocations` states the precise
  register and interval frame when only the cursor changes. `cached`
  supplies the two handoffs on every supported setup exit.
* `Readback.score`, `Readback.gram`, `Readback.cached`, `WarmExit.slices`
  and `warm_scheduled` identify the actual data. `load_trace` isolates
  the two instructions that publish D and gives the charge of the load.

The return PC is the next instruction in the caller. No high allocation,
root save or list execution occurs in these fragments.
-/
namespace CVPRelease.ListHeaders

open LinftySVP.Algorithm (Memory Program State run)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open TapeRAM (Tape)
open ActualTags (queries)
open HotSetup (Ready finish)
open CVPBase.Distance (denominator)
open FlagImage (Local)

def directText : Text := text .direct
def leftText : Text := text .left
def rightText : Text := text .right

/-- The instruction list is independent of the host PC for every variant. -/
theorem fixed (v : Variant) (pc : ℕ) : code v pc = code v 0 := by
  have blk (os : Ops) (p : ℕ) : TapeRAM.image (block os) p = TapeRAM.image (block os) 0 :=
    WalkAdvance.block_fixed os p 0
  cases v <;> simp only [code, text, suffix, HotSetup.seq_image, blk]

variable {m n p f b : ℕ} {v : Variant} {a : Args} {d : View} {s : Memory}
  {B : Basis m n} {t₀ t : Fin m → ℚ} {w : Tape n} {c : Call}
  {P : Program} {x z u : State}

theorem Header.values (h : Header m n a d s) :
    s 113 = a.F ∧ s 160 = m ∧ s 161 = n ∧ s 162 = d.columns ∧ s 163 = d.D ∧
    s 180 = a.p ∧ s 181 = d.matrix ∧ s 182 = d.target ∧ s 183 = a.moves ∧ s 184 = a.K ∧
    s 165 = a.split ∧ s 166 = a.a ∧ s 171 = a.x ∧ s 172 = a.y ∧
    s 185 = d.D ∧ s 186 = a.b ∧ s 187 = a.q ∧ s 188 = a.cache :=
  ⟨h.free, h.rows, h.cols, h.columns, h.gramScale, h.wire, h.matrix, h.target, h.moves,
    h.count, h.split, h.exponent, h.x, h.y, h.scoreScale, h.b, h.q, h.cache⟩

/-- The instruction path needs no logical contents for arrays it never
dereferences. In particular the direct image can run from low words alone. -/
theorem execution (input : Input v m n a d x.mem) (tail : Guest.Clean a.F x.mem)
    (live : x.halted = false) (site : Guest.Placed P x.pc (code v x.pc)) :
    let k := ticks v
    let T := price v m n a d x.pc
    ∃ y, Placed v m n a d P x y ∧ Local P x y T ∧
      run P k x = PMF.pure y ∧ y.pc = x.pc+k ∧ y.halted = false ∧
      Header m n a d y.mem ∧ Loaded v m n a x.mem y.mem ∧
      Runs (window m n a d) (text v) x.mem k (writes v)
        (fun u => u = y.mem ∧ Result v m n a d x.mem u) ∧
      PrefixIn (text v) x.mem k (writes v) ∧ WritePrefix P x k (writes v) ∧
      SameOutside (writes v) x.mem y.mem ∧ DenomRAM.Billed P x y k ∧
      y.time ≤ x.time + T ∧ T ≤ budget m n a d x.pc ∧ TapeRAM.PrefixSafe P x k T (writes v) ∧
      (∀ j ≤ k, ∀ r ∈ (run P j x).support, Guest.Clean a.F r.mem ∧
        ∀ i, 257 ≤ i → i < a.F → r.mem i = x.mem i) ∧
      ∀ fuel, run P (k+fuel) x = run P fuel y := by
  intro k T
  obtain ⟨y, h⟩ := placed input live site
  exact ⟨y, h, h.local_run, h.deterministic, h.next, h.live, h.header, h.loaded, h.library,
    h.prefixIn, h.targets, h.frame, h.bill, h.cost, price_le .., h.prefix_safe,
    fun _ hj _ hz => ⟨(h.frames hj hz).clean tail, (h.frames hj hz).before⟩, h.resume⟩

/-- Common semantic result with an exact first-clean frontier. For callers
that only maintain a clean upper tail the weaker premise in `deliver` suffices. -/
theorem release (input : Input v m n a d x.mem) (data : Resident a d B t₀ t x.mem)
    (moves : 257 ≤ a.moves) (valid : Valid v a) (first : FirstClean a.F x.mem)
    (live : x.halted = false) (site : Guest.Placed P x.pc (code v x.pc)) :
    ∃ y, Delivered v m n a d B t₀ t P x y ∧
      Runs (window m n a d) (text v) x.mem (ticks v) (writes v) (fun s =>
        s = y.mem ∧ Published m n a d B t₀ t s ∧ FirstClean (s 113).toNat s ∧
        prefixRows s n = selectedRows v x.mem n) ∧
      PrefixIn (text v) x.mem (ticks v) (writes v) ∧ SameOutside (writes v) x.mem y.mem ∧
      Local P x y (price v m n a d x.pc) ∧
      ∀ j ≤ ticks v, ∀ r ∈ (run P j x).support, FirstClean a.F r.mem := by
  obtain ⟨y, h⟩ := deliver input data moves valid ((first a.F).mpr le_rfl) live site
  exact ⟨y, h, h.exactPath.runs ⟨rfl, h.published, h.first first, h.selected input.ports⟩,
    h.prefixIn, h.frame, h.local_run, fun _ hj _ hz => (h.frames hj hz).least first⟩

/-- Minimal direct readback. Only n columns of height m are needed at
226. The score vector supplies the integer target of the representation. -/
theorem direct_columns (input : Input .direct m n a d x.mem)
    (scale : d.D = denominator B t) (valid : Valid .direct a)
    (loc : 257 ≤ a.p ∧ 257 ≤ a.moves ∧ 257 ≤ d.matrix ∧ 257 ≤ d.target ∧
      257 ≤ d.columns ∧ 257 ≤ a.cache)
    (wire : WordsAt x.mem a.p (CVPRelease.Input.fields B t))
    (matrix : Edge.TableAt x.mem d.matrix (ScoreRAM.clearedX B t))
    (target : Edge.RowAt x.mem d.target (ScoreRAM.clearedV B t))
    (columns : Edge.TableAt x.mem d.columns (GramScale.columns B t))
    (cache : CacheRAM.Materialized a.cache (LevelReuse.prepare B t) x.mem)
    (clean : Guest.Clean a.F x.mem) (live : x.halted = false)
    (site : Guest.Placed P x.pc (code .direct x.pc)) :
    ∃ y, Placed .direct m n a d P x y ∧ Header m n a d y.mem ∧ Guest.Clean a.F y.mem ∧
      WordsAt y.mem (y.mem 180).toNat (CVPRelease.Input.fields B t) ∧
      WordsAt y.mem (y.mem 180).toNat (Spec.basisFields B) ∧
      Edge.TableAt y.mem (y.mem 181).toNat (ScoreRAM.clearedX B t) ∧
      Edge.RowAt y.mem (y.mem 182).toNat (ScoreRAM.clearedV B t) ∧
      Edge.TableAt y.mem (y.mem 162).toNat (GramScale.columns B t) ∧
      GramRebase.Represents (Edge.tableView y.mem (y.mem 162).toNat n m)
        (Edge.rowView y.mem (y.mem 182).toNat m) (y.mem 163) B t ∧
      CacheRAM.Materialized (y.mem 188).toNat (LevelReuse.prepare B t) y.mem ∧
      prefixRows y.mem n = GridArgs.coldRows n x.mem ∧ y.mem 186 = 0 ∧ y.mem 187 = 1 := by
  obtain ⟨y, r⟩ := placed input live site
  obtain ⟨lp, lm, lx, lt, lc, lk⟩ := loc
  have fr := r.kept.high
  have saved := fr.words lp wire
  have cs : Edge.TableAt y.mem d.columns (GramScale.columns B t) :=
    fun j i => (fr _ (by omega)).trans (columns j i)
  have ts : Edge.RowAt y.mem d.target (ScoreRAM.clearedV B t) :=
    fun i => (fr _ (by omega)).trans (target i)
  have count : x.mem 127 = (a.K : ℤ) := input.ports.count
  refine ⟨y, r, r.header, r.kept.clean clean, ?_⟩
  rw [r.header.wire, r.header.matrix, r.header.target, r.header.columns, r.header.cache,
    r.header.gramScale, r.header.b, r.header.q, scale]
  simp only [Int.toNat_natCast]
  refine ⟨saved, (WarmTargets.words_split.mp saved).1,
    fun i j => (fr _ (by omega)).trans (matrix i j), ts, cs, ?_,
    WarmClear.Caches.keep_cache cache (fun i lo _ => fr i (by omega)), ?_, valid.direct rfl⟩
  · have hx : Edge.tableView y.mem d.columns n m = GramScale.columns B t :=
      funext fun j => funext (cs j)
    have ht : Edge.rowView y.mem d.target m = ScoreRAM.clearedV B t := funext ts
    rw [hx, ht]
    unfold ScoreRAM.clearedV
    rw [← Twice.inputDen_eq]
    exact GramRebase.original B t
  · rw [r.moves lm, GridArgs.coldRows, input.ports.moves, count,
      Int.toNat_natCast, Int.toNat_natCast]

/-- The first query loads from the side rooted at 219 and uses cache 233. -/
theorem left (r : Ready true x p f b B t w z) (hp : p ≤ f)
    (old : Retained (finish f m n) z.mem u.mem) (desc : Descriptors .left z.mem u.mem)
    (call : Scalars c u.mem) (live : u.halted = false)
    (site : Guest.Placed P u.pc (code .left u.pc)) :
    ∃ y, Handoff .left p f b c B t w P u y ∧ y.mem 180 = u.mem 239 ∧
      y.mem 188 = u.mem 233 ∧ y.mem 163 = u.mem (WarmClear.scaleAt (u.mem 219).toNat m n) ∧
      y.mem 185 = (denominator B (queries B t w).1 : ℤ) ∧
      Readback B t (queries B t w).1 y.mem := by
  obtain ⟨y, h⟩ := handoff r hp old desc call live site
  exact ⟨y, h, h.own.original, h.own.ownCache, h.locations.2.2.2.2.1,
    h.own.score.trans h.own.actual, h.published.data⟩

/-- The second query needs neither the first two descriptors nor register 218. -/
theorem right (r : Ready true x p f b B t w z) (hp : p ≤ f)
    (old : Retained (finish f m n) z.mem u.mem) (desc : Descriptors .right z.mem u.mem)
    (call : Scalars c u.mem) (live : u.halted = false)
    (site : Guest.Placed P u.pc (code .right u.pc)) :
    ∃ y, Handoff .right p f b c B t w P u y ∧ y.mem 180 = u.mem 239 ∧
      y.mem 188 = u.mem 234 ∧ y.mem 163 = u.mem (WarmClear.scaleAt (u.mem 232).toNat m n) ∧
      y.mem 185 = (denominator B (queries B t w).2 : ℤ) ∧
      Readback B t (queries B t w).2 y.mem := by
  obtain ⟨y, h⟩ := handoff r hp old desc call live site
  exact ⟨y, h, h.own.original, h.own.ownCache, h.locations.2.2.2.2.1,
    h.own.score.trans h.own.actual, h.published.data⟩

#print axioms slots
#print axioms links
#print axioms copyOps
#print axioms directOps
#print axioms pointerOps
#print axioms loadOps
#print axioms suffix
#print axioms text
#print axioms directText
#print axioms leftText
#print axioms rightText
#print axioms code
#print axioms ticks
#print axioms fixed
#print axioms Header.values
#print axioms runs
#print axioms uniform
#print axioms execution
#print axioms release
#print axioms direct
#print axioms direct_columns
#print axioms left
#print axioms right
#print axioms from_grid
#print axioms warm_rows
#print axioms warm_scheduled
#print axioms warm_trace
#print axioms after_allocations
#print axioms cached
#print axioms Boundary.cold
#print axioms Boundary.minimum
#print axioms Boundary.empty
#print axioms Boundary.both
#print axioms Boundary.Rectangle.rectangle

/- Check supporting lemmas not already printed in their source files. -/
#print axioms deterministic
#print axioms length
#print axioms selected
#print axioms Ports.bound
#print axioms Ports.copied
#print axioms transfer_zero
#print axioms Copied.keep
#print axioms word
#print axioms Frame.high
#print axioms ticks_bound
#print axioms address_bound
#print axioms ticks_le
#print axioms Placed.header
#print axioms Placed.loaded
#print axioms Placed.kept
#print axioms Placed.resume
#print axioms Placed.frames
#print axioms Placed.readback
#print axioms Readback.scoring
#print axioms Header.move_length
#print axioms Header.rowsAt
#print axioms Placed.moves
#print axioms Side.duration
#print axioms wire_end
#print axioms Descriptors.refl
#print axioms selected_ptr
#print axioms Bank.keep
#print axioms rows_base
#print axioms Retained.table
#print axioms left_inherited
#print axioms right_inherited
#print axioms Boundary.bankAt
#print axioms Boundary.first_of_last

end CVPRelease.ListHeaders
