import ExactCVP.ReleaseSpineRAM
import ExactCVP.ReleaseSpineRise
import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage

/-! # The saved descriptor and the nine instructions before the spine -/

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

/-- The two words are copied without imposing a sign convention or reducing them. -/
def links : List Transfers.Link :=
  [(r[205],r[161]), (r[210],r[188]), (r[211],r[20]), (r[212],r[171]),
   (r[213],r[172]), (r[217],r[113]), (r[165],r[113]), (r[166],r[188])]

def setup : Text := block (Transfers.ops links)
def text : Text := .seq setup SpineRAM.text
def program (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem setup_size : (lowered setup).size = 9 := rfl
theorem text_size : (lowered text).size = 239 := congrArg₂ Nat.add setup_size SpineRAM.text_size
theorem program_length (pc : ℕ) : (program pc).length = 239 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, text_size]

theorem image (pc : ℕ) :
    program pc = Transfers.program links pc ++ SpineRAM.program (pc+9) := by
  change fragment ctl (.seq (lowered setup) (lowered SpineRAM.text)) pc = _
  rw [LinftySVP.Algorithm.Structured.fragment_seq,setup_size]
  rfl

theorem coin_free : coinFree (lowered text) = true := rfl

/-- Only the six original words retained for the ascent. -/
structure Metadata (m n g : ℕ) (D : ℤ) (d a : ℕ) (u : Memory) : Prop where
  ambient : u 160 = (m : ℤ)
  rank : u 161 = (n : ℤ)
  columns : u 162 = (g : ℤ)
  scale : u 163 = D
  origin : u 165 = (d : ℤ)
  base : u 166 = (a : ℤ)

/-- The old arrays are resident below the first clean address. Their order
and the contents of intervening words are immaterial. -/
structure Layout (m n g a d : ℕ) : Prop where
  high : 279 ≤ d
  columns : 265 ≤ g
  packedEnd : g + (n+1)*m ≤ d
  base : 265 ≤ a
  cacheEnd : a + CacheRAM.cells n ≤ d

theorem Layout.spine (h : Layout m n g a d) : SpineRAM.Layout a d n :=
  ⟨le_trans (by decide) h.base, le_trans (by decide) h.high, .inl h.cacheEnd⟩

/-- No constraint is put on incoming 165, 166, the window ports or scratch.
The descriptor contents are opaque to the descent. -/
structure Input (X : Data m n) (y : Column m) (D : ℤ)
    (g a d : ℕ) (p : Fraction) (u : Memory) : Prop where
  layout : Layout m n g a d
  positive : 0 < n
  cursor : u 113 = (d : ℤ)
  descriptor : u 148 = ((d-14 : ℕ) : ℤ)
  ambient : u 160 = (m : ℤ)
  rank : u 161 = (n : ℤ)
  columns : u 162 = (g : ℤ)
  scale : u 163 = D
  num : u 171 = p.num
  den : u 172 = p.den
  base : u 188 = (a : ℤ)
  packed : GramRAM.Packed u g X y
  resident : CacheRAM.Materialized a (cache D X y) u
  clean : Guest.Clean d u

/-- Every address in the old high arena, including the frame word at 257. -/
def Earlier (d : ℕ) (u v : Memory) : Prop := ∀ r, 257 ≤ r → r < d → v r = u r

theorem Earlier.descriptor (h : Earlier d u v) (hd : 279 ≤ d) {xs : List ℤ}
    (len : xs.length = 14) (saved : WordsAt u (d-14) xs) : WordsAt v (d-14) xs := by
  intro i
  have := i.isLt
  exact (h _ (by omega) (by omega)).trans (saved i)

theorem Earlier.packed (h : Earlier d u v) (high : 257 ≤ g)
    (enough : g + (n+1)*m ≤ d) (cols : GramRAM.Packed u g X y) :
    GramRAM.Packed v g X y := by
  intro i hi b
  have addr : g+i*m+b.val ∈ rg g ((n+1)*m) :=
    Edge.row_mem g (⟨i, by omega⟩ : Fin (n+1)) b
  rw [mem_rg] at addr
  exact (h _ (by omega) (by omega)).trans (cols i hi b)

def setupWidth (a d n F : ℕ) := n.size + a.size + d.size + F

theorem links_valid : Transfers.valid links := by
  simp [Transfers.valid,links,Transfers.src,Transfers.dest,List.nodup_cons]

theorem Input.bounded (x : Input X y D g a d p u) :
    Transfers.bounded links (setupWidth a d n (inputBits (cache D X y) p)) u := by
  simp only [Transfers.bounded,links,List.forall_mem_cons,List.not_mem_nil,
    IsEmpty.forall_iff,implies_true,and_true]
  change bits (u 161) ≤ _ ∧ bits (u 188) ≤ _ ∧ bits 0 ≤ _ ∧ bits (u 171) ≤ _ ∧
    bits (u 172) ≤ _ ∧ bits (u 113) ≤ _ ∧ bits (u 113) ≤ _ ∧ bits (u 188) ≤ _
  have cast (b : ℕ) : bits (b : ℤ) = b.size := rfl
  simp only [x.rank,x.base,x.cursor,x.num,x.den,cast,show bits 0 = 0 from rfl,
    setupWidth,inputBits]
  omega

theorem mem_setup {r : ℕ} : r ∈ Transfers.touched links ↔
    r = 20 ∨ r = 165 ∨ r = 166 ∨ r = 205 ∨ (210 ≤ r ∧ r ≤ 213) ∨ r = 217 := by
  simp [Transfers.touched,Transfers.writes,links,Transfers.dest]
  omega

structure Installed (m n g : ℕ) (D : ℤ) (a d : ℕ) (C : Cache n)
    (p : Fraction) (v : Memory) : Prop where
  metadata : Metadata m n g D d a v
  ports : WindowStep.Input a 0 C p v
  cursor : v 217 = (d : ℤ)

theorem install (x : Input X y D g a d p u) (h : Transfers.loaded links u v)
    (fr : SameOutside (Transfers.touched links) u v) :
    Installed m n g D a d (cache D X y) p v := by
  have keep (r : ℕ) (hr : 160 ≤ r ∧ r ≤ 163 ∨ 257 ≤ r) : v r = u r :=
    fr r (by rw [mem_setup]; omega)
  have high := x.layout.base
  have mat := SpineRAM.cache_keep (v := v) x.resident (fun _ lo _ => keep _ (by omega))
  exact ⟨⟨(keep _ (by decide)).trans x.ambient, (keep _ (by decide)).trans x.rank,
    (keep _ (by decide)).trans x.columns, (keep _ (by decide)).trans x.scale,
    (h (r[165],r[113]) (by decide)).trans x.cursor,
    (h (r[166],r[188]) (by decide)).trans x.base⟩,
    ⟨(h (r[205],r[161]) (by decide)).trans x.rank,
    (h (r[210],r[188]) (by decide)).trans x.base, h (r[211],r[20]) (by decide),
    (h (r[212],r[171]) (by decide)).trans x.num,
    (h (r[213],r[172]) (by decide)).trans x.den,mat⟩,
    (h (r[217],r[113]) (by decide)).trans x.cursor⟩

#print axioms links
#print axioms setup
#print axioms text
#print axioms program
#print axioms image
#print axioms install
end CVPRelease.DownStart
