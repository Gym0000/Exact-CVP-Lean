import ExactCVP.ReleaseDownStartLink

/-! # Realizability of the entrance with arbitrary scratch and descriptor data -/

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

namespace Tests

/-- Clip a test memory at its specified clean frontier. -/
noncomputable def clip (d : ℕ) (raw : ℕ → ℤ) : Memory :=
  Finsupp.onFinset (Finset.range d) (fun r => if r < d then raw r else 0)
    (by intro r h; rw [Finset.mem_range]; by_contra hn; simp [hn] at h)

theorem clip_read {r : ℕ} (lt : r < d) (raw : ℕ → ℤ) : clip d raw r = raw r := by
  simp [clip,lt]

theorem clip_clean (d : ℕ) (raw : ℕ → ℤ) : Guest.Clean d (clip d raw) := by
  intro r hr
  simp [clip, Nat.not_lt.mpr hr]

def cacheBase (m n : ℕ) := 265 + (n+1)*m
def minimum (m n : ℕ) := cacheBase m n + CacheRAM.cells n + 14

def payload (X : Data m n) (y : Column m) (D : ℤ) :=
  (zm (Matrix.of X) ++ List.ofFn y) ++ CacheRAM.words (cache D X y)

theorem payload_length (X : Data m n) (y : Column m) (D : ℤ) :
    265 + (payload X y D).length + 14 = minimum m n := by
  rw [payload,List.length_append,List.length_append,ShearRAM.matrix_length,
    List.length_ofFn,CacheRAM.words_length,minimum,cacheBase,Nat.succ_mul]
  omega

def low (m n d : ℕ) (D : ℤ) (p : Fraction) (dirty : Memory) (r : ℕ) : ℤ :=
  if r = 113 then d else if r = 148 then ((d-14 : ℕ) : ℤ) else if r = 160 then m
  else if r = 161 then n else if r = 162 then 265 else if r = 163 then D
  else if r = 171 then p.num else if r = 172 then p.den
  else if r = 188 then cacheBase m n else dirty r

def cell (X : Data m n) (y : Column m) (D : ℤ) (d : ℕ) (p : Fraction)
    (ds : List ℤ) (dirty : Memory) (r : ℕ) : ℤ :=
  if d-14 ≤ r then ds[r-(d-14)]?.getD 0
  else if 265 ≤ r ∧ r < 265 + (payload X y D).length then (payload X y D)[r-265]?.getD 0
  else low m n d D p dirty r

def inputs : Finset ℕ := {113,148,160,161,162,163,171,172,188}

/-- The descriptor can touch the last cache word on its left and the
first record on its right. An arbitrary gap before the descriptor is legal. -/
theorem fixture (X : Data m n) (y : Column m) (pos : 0 < D) (hn : 0 < n)
    (hd : minimum m n ≤ d) (p : Fraction) (dirty : Memory) (ds : List ℤ)
    (len : ds.length = 14) :
    ∃ u, Input X y D 265 (cacheBase m n) d p u ∧ WordsAt u (d-14) ds ∧
      ∀ r, r < 265 → r ∉ inputs → u r = dirty r := by
  let raw := cell X y D d p ds dirty
  let u := clip d raw
  have room := (payload_length X y D).le.trans hd
  have high : 279 ≤ d := by omega
  have read (r : ℕ) (hr : r < 265) : u r = low m n d D p dirty r := by
    rw [show u = clip d raw from rfl,clip_read (by omega)]
    simp [raw,cell,show ¬ d-14 ≤ r by omega,show ¬ 265 ≤ r by omega]
  have pack : WordsAt u 265 (payload X y D) := by
    intro i
    have hi := i.isLt
    have lt : 265 + i.val < d := by omega
    rw [show u = clip d raw from rfl,clip_read lt]
    simp [raw,cell,show ¬ d-14 ≤ 265+i.val by omega,hi]
  rw [payload,ShearRAM.words_append,ShearRAM.words_append,List.length_append,
    ShearRAM.matrix_length,List.length_ofFn,← Nat.succ_mul] at pack
  have mat : CacheRAM.Materialized (cacheBase m n) (cache D X y) u :=
    AdjCheck.of_words pos pack.2
  have cols : GramRAM.Packed u 265 X y :=
    GramRAM.packed_iff.mpr ⟨Edge.tableAt_iff_words.mpr pack.1.1,Edge.rowAt_iff_words.mpr pack.1.2⟩
  have lay : Layout m n 265 (cacheBase m n) d := by
    unfold minimum cacheBase at hd
    unfold cacheBase
    constructor <;> omega
  refine ⟨u,⟨lay,hn,?_,?_,?_,?_,?_,?_,?_,?_,?_,cols,mat,clip_clean d raw⟩,?_,?_⟩
  · rw [read _ (by decide)];rfl
  · rw [read _ (by decide)];rfl
  · rw [read _ (by decide)];rfl
  · rw [read _ (by decide)];rfl
  · rw [read _ (by decide)];rfl
  · rw [read _ (by decide)];rfl
  · rw [read _ (by decide)];rfl
  · rw [read _ (by decide)];rfl
  · rw [read _ (by decide)];rfl
  · intro i
    have hi := i.isLt
    rw [show u = clip d raw from rfl,clip_read (by omega)]
    simp [raw,cell,hi]
  · intro r hr hr'
    rw [read r hr]
    simp only [inputs,Finset.mem_insert,Finset.mem_singleton,not_or] at hr'
    unfold low
    split_ifs <;> first | rfl | omega

def host (before after : Program) : Program := before ++ (program before.length ++ after)

theorem host_at (before after : Program) :
    At (host before after) before.length (program before.length) := by
  have h := (At.self (before ++ (program before.length ++ after))).right.left
  rw [Nat.zero_add] at h
  exact h

/-- Nonvacuity for every independent current basis, any positive signed
seed and arbitrary surrounding code. No extra hypothesis on the cache. -/
theorem canonical (ind : LinearIndependent ℚ A.col) (hn : 0 < n)
    (hd : minimum m n ≤ d) (pos : 0 < SpineRise.ratio p)
    (t : Fin m → ℚ) (dirty : Memory) (ds : List ℤ) (len : ds.length = 14)
    (before after : Program) :
    let X := GramScale.columns A t
    let y := GramScale.rhs A t
    let D := Twice.inputDen A t
    ∃ entry mid z : State, entry.pc = before.length ∧
      (∀ r, r < 265 → r ∉ inputs → entry.mem r = dirty r) ∧
      WordsAt entry.mem (d-14) ds ∧ WordsAt z.mem (d-14) ds ∧
      Placed X y D 265 (cacheBase m n) d (gsLengthSq A) (SpineRise.ratio p) p
        (host before after) entry mid z (before.length+239) := by
  intro X y D
  have rep := GramRebase.original A t
  obtain ⟨u,x,saved,free⟩ := fixture X y rep.pos hn hd p dirty ds len
  let e : State := {LinftySVP.Algorithm.init u with pc := before.length}
  obtain ⟨mid,z,h⟩ := placed (entry:=e) rep ind pos rfl x rfl (host_at before after) le_rfl
  exact ⟨e,mid,z,rfl,free,saved,h.output.saved.descriptor x.layout.high len saved,h⟩

#print axioms host
#print axioms fixture
#print axioms canonical
end Tests
end CVPRelease.DownStart
