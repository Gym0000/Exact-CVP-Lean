import ExactCVP.ReleaseDownStartExitPlaced

/-! # Handing live child rows and the original frame to the list layer -/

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

/-- Precisely the two fields used from the fourteen saved words. -/
structure Fields (d b c : ℕ) (u : Memory) : Prop where
  split : u (d-14+7) = (b : ℤ)
  cap : u (d-14+8) = (c : ℤ)

theorem Fields.of_words {ds : List ℤ} (len : ds.length = 14)
    (atBase : WordsAt u (d-14) ds) (hb : ds[7]? = some (b : ℤ))
    (hc : ds[8]? = some (c : ℤ)) : Fields d b c u := by
  rw [List.getElem?_eq_getElem (by omega)] at hb hc
  exact ⟨(atBase ⟨7,by omega⟩).trans (Option.some.inj hb),
    (atBase ⟨8,by omega⟩).trans (Option.some.inj hc)⟩

theorem Fields.keep (h : Fields d b c u) (high : 279 ≤ d)
    (old : Earlier d u v) : Fields d b c v :=
  ⟨(old _ (by omega) (by omega)).trans h.split,
    (old _ (by omega) (by omega)).trans h.cap⟩

/-- Only the restored metadata and the needed components of the original
record. There is no condition on 113, 148, 188, 205, 218 or the scratch bank. -/
structure Restored (m n g : ℕ) (D : ℤ) (d a f ch N i k : ℕ) (p : Fraction)
    (u : Memory) : Prop where
  metadata : Metadata m n g D d a u
  frontier : u 164 = (f : ℤ)
  child : u 167 = (ch : ℤ)
  count : u 168 = (N : ℤ)
  num : u 171 = p.num
  den : u 172 = p.den
  index : u 173 = (i : ℤ)
  cut : u 174 = (k : ℤ)
  cursor : u 217 = (d : ℤ)

/-- The child can be empty, and a full cut needs zero words per child. -/
structure Sources (X : Data m n) (y : Column m) (D : ℤ) (g a d b c f ch k : ℕ)
    (xs : List (Coeff (n-k))) (u : Memory) : Prop where
  layout : Layout m n g a d
  frontier : d ≤ f
  positive : 0 < n
  split : 15*b ≤ n
  cut : k ≤ n
  childHigh : 256 < ch
  childEnd : ch + xs.length*(n-k) ≤ f
  fields : Fields d b c u
  packed : GramRAM.Packed u g X y
  cacheAt : CacheRAM.Materialized a (cache D X y) u
  table : Edge.TableAt u ch xs.get
  clean : Guest.Clean f u

theorem Sources.context (src : Sources X y D g a d b c f ch k xs u) (i : ℕ) (p : Fraction) :
    LayerTables.Context (listArgs n b c i f) p a xs.length m k := by
  have rank : 15*b+(n-15*b) = n := Nat.add_sub_of_le src.split
  constructor
  · change k ≤ 15*b+(n-15*b)
    rw [rank]
    exact src.cut
  · exact le_trans (by decide) (src.layout.high.trans src.frontier)
  · exact lt_of_lt_of_le (by decide) src.layout.base
  · change a + CacheRAM.cells (15*b+(n-15*b)) ≤ f
    rw [rank]
    exact src.layout.cacheEnd.trans src.frontier

def layerWidth (n i f g a b c : ℕ) (D : ℤ) :=
  n.size + i.size + f.size + g.size + bits D + a.size + b.size + c.size

theorem Restored.width {N : ℕ} (h : Restored m n g D d a f ch N i k p u)
    (ds : Fields d b c u) : exitWidth d u = layerWidth n i f g a b c D := by
  change _ + bits (u (d-14+8)) = _
  rw [show firstField d = d-14+7 from rfl,ds.split,ds.cap,h.metadata.rank,h.index,
    h.frontier,h.metadata.columns,h.metadata.scale,h.metadata.base]
  rfl

theorem ExitWords.args {N : ℕ} (out : ExitWords d u v)
    (h : Restored m n g D d a f ch N i k p u) (ds : Fields d b c u) :
    ForestArgs.Input (listArgs n b c i f) v :=
  ⟨out.rank.trans h.metadata.rank,out.current.trans h.metadata.rank,out.split.trans ds.split,
    out.cap.trans ds.cap,out.index.trans h.index,out.confidence,out.frontier.trans h.frontier,
    out.mode⟩

/-- The caller receives the exact forest arguments, the complete table
inputs and the unchanged materialized cache at the address in 184. -/
structure Handoff (X : Data m n) (y : Column m) (D : ℤ) (g a d b c i f ch k : ℕ)
    (xs : List (Coeff (n-k))) (p : Fraction) (z : State) : Prop where
  descriptor : z.mem 148 = ((d-14 : ℕ) : ℤ)
  args : ForestArgs.Input (listArgs n b c i f) z.mem
  feed : LayerScale.Feed (listArgs n b c i f) X y D g ch k xs p z
  context : LayerTables.Context (listArgs n b c i f) p a xs.length m k
  address : z.mem 184 = (a : ℤ)
  cacheAt : CacheRAM.Materialized a (cache D X y) z.mem
  fields : Fields d b c z.mem
  restored : Restored m n g D d a f ch xs.length i k p z.mem

theorem ExitPlaced.handoff (ex : ExitPlaced d P entry z L)
    (h : Restored m n g D d a f ch xs.length i k p entry.mem)
    (src : Sources X y D g a d b c f ch k xs entry.mem) :
    Handoff X y D g a d b c i f ch k xs p z := by
  have args := ex.out.args h src.fields
  have lo := src.layout.high
  have low := src.layout.columns
  have base := src.layout.base
  have endAt := src.frontier
  have keep (r : ℕ) (hr : 160 ≤ r) (hr' : r ≤ 179) := ex.keep r (.inl ⟨hr,hr'⟩)
  have old : Earlier d entry.mem z.mem := fun r lr _ => ex.keep r (by omega)
  have md := h.metadata
  have new : Metadata m n g D d a z.mem :=
    ⟨(keep _ (by decide) (by decide)).trans md.ambient,
      (keep _ (by decide) (by decide)).trans md.rank,
      (keep _ (by decide) (by decide)).trans md.columns,
      (keep _ (by decide) (by decide)).trans md.scale,
      (keep _ (by decide) (by decide)).trans md.origin,
      (keep _ (by decide) (by decide)).trans md.base⟩
  have now : Restored m n g D d a f ch xs.length i k p z.mem :=
    ⟨new,(keep _ (by decide) (by decide)).trans h.frontier,
      (keep _ (by decide) (by decide)).trans h.child,
      (keep _ (by decide) (by decide)).trans h.count,
      (keep _ (by decide) (by decide)).trans h.num,
      (keep _ (by decide) (by decide)).trans h.den,
      (keep _ (by decide) (by decide)).trans h.index,
      (keep _ (by decide) (by decide)).trans h.cut,
      (ex.keep _ (by decide)).trans h.cursor⟩
  have lay : WindowTable.Layout g ch f m n k xs.length :=
    ⟨by omega,src.childHigh,src.layout.packedEnd.trans endAt,src.childEnd⟩
  have high := src.childHigh
  have tab : Edge.TableAt z.mem ch xs.get :=
    fun r j => (ex.keep _ (by omega)).trans (src.table r j)
  have cl : Guest.Clean f z.mem := fun r hr => (ex.keep _ (by omega)).trans (src.clean _ hr)
  exact ⟨ex.out.descriptor,args,⟨ForestArgs.list_valid src.positive src.split,rfl,src.cut,
    args,now.num,now.den,new.ambient,ex.out.cols.trans md.columns,now.cut,now.count,
    ex.out.scale.trans md.scale,now.child,lay,old.packed (by omega) src.layout.packedEnd
    src.packed,tab,cl,ex.exec.live⟩,src.context i p,ex.out.base.trans md.base,
    SpineRAM.cache_keep src.cacheAt (fun r lr _ => ex.keep r (by omega)),
    src.fields.keep lo old,now⟩

theorem to_layer (h : Restored m n g D d a f ch xs.length i k p entry.mem)
    (src : Sources X y D g a d b c f ch k xs entry.mem)
    (live : entry.halted = false) (here : At P entry.pc (exitProgram entry.pc)) :
    let w := layerWidth n i f g a b c D
    let L := entry.pc+22
    ∃ z, ExitPlaced d P entry z L ∧ Handoff X y D g a d b c i f ch k xs p z ∧
      Runs (exitWindow d w) exitText entry.mem 22 exitWrites
        (fun v => ExitWords d entry.mem v ∧ ForestArgs.Input (listArgs n b c i f) v) ∧
      Local P entry z (exitCost d w L) ∧ PrefixIn exitText entry.mem 22 exitWrites ∧
      SameOutside exitWrites entry.mem z.mem ∧ z.pc = L ∧ run P 22 entry = PMF.pure z := by
  intro w L
  obtain ⟨z,out,go⟩ := exit_placed src.layout.high h.cursor live
  have ex := go P here L le_rfl
  have link := ex.handoff h src
  have eq : exitWidth d entry.mem = w := h.width src.fields
  rw [← eq]
  exact ⟨z,ex,link,⟨z.mem,22,ex.exec.path,le_rfl,⟨out,link.args⟩,ex.exec.frame,ex.exec.pre⟩,
    ex.paid,ex.exec.pre,ex.exec.frame,ex.exec.pc,ex.exec.span.run⟩

#print axioms Fields.of_words
#print axioms Sources.context
#print axioms Restored.width
#print axioms ExitPlaced.handoff
#print axioms to_layer
end CVPRelease.DownStart
