import ExactCVP.ReleaseQueryRAMLink

/-! # Paid generation of the complete guest source -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.Machine.Primitives (coinFree)

variable {P : Program} {x y v : State} {E : Finset ℕ} {t : Text} {j b : ℕ}

open LinftySVP.Algorithm (loadBits)
variable {d l : ℕ}

/-- The wire destination holds the actual length and tags. The original
integer field list remains usable independently of the tagged buffer. -/
structure Encoded (r d w : ℕ) (A : Basis m n) (s : Memory) : Prop where
  output : Output r w A s
  source : Install.Source d (Spec.svpBits A) s
  stores : Spec.Stores (OutStream.bufferView d s) (Spec.svpBits A)
  loaded : ∀ i ≤ (Spec.svpBits A).length, s (d+i) = loadBits (Spec.svpBits A) i
  fits : 1 + (Spec.svpBits A).length ≤ capacity m n w

theorem stream_run (lay : OutStream.Layout W false r d (count m n) (width m n w))
    (inp : OutStream.Input s r d (Spec.basisFields A))
    (fits : OutStream.Widths (Spec.basisFields A) (width m n w)) (hw : width m n w ≤ W.width) :
    Runs W OutStream.stream s (OutStream.ticks false (count m n) (width m n w))
      (OutStream.writes d (1+(Spec.svpBits A).length)) (Encoded r d w A) := by
  have len : (Spec.basisFields A).length = count m n := Wire.basisFields_length _
  rw [← len] at lay ⊢
  apply (OutStream.stream_runs lay inp fits hw).result
  intro u _ h
  have saved := h.toResult.input_of_layout lay fits inp
  have fit := fits.fits false
  rw [len] at fit
  exact ⟨Output.ofWords saved.data fits,h.toResult.source,h.toResult.stores,h.toResult.read,fit⟩

/-- The two machine loops and the encoder share a single prefix certificate.
The destination may reuse old source storage once all matrix reads finish. -/
theorem wire_run (lay : Layout W p q r m n) (inp : Input p q r e X D s)
    (rep : Represents X e A) (bound : Bounds w e X D) (hw : width m n w ≤ W.width)
    (dest : s 204 = (d : ℤ))
    (enc : OutStream.Layout W false r d (count m n) (width m n w)) :
    Runs W wireText s (wireTicks m n w)
      (wireWrites r d m n (Spec.svpBits (Rect.computeQuery A D)).length)
      (Encoded r d w (Rect.computeQuery A D)) := by
  apply (query_run lay inp rep bound hw).seq
  rintro u fr ⟨out,saved⟩
  have ptr := ((lay.preserved fr).1 204 (by decide) (by decide)).trans dest
  apply (link_input lay saved.args hw out ptr).seq
  exact fun _ _ input => stream_run enc input out.fits hw

theorem wire_placed (lay : Layout W p q r m n) (inp : Input p q r e X D x.mem)
    (rep : Represents X e A) (bound : Bounds w e X D) (hw : width m n w ≤ W.width)
    (dest : x.mem 204 = (d : ℤ))
    (enc : OutStream.Layout W false r d (count m n) (width m n w))
    (live : x.halted = false) (here : At P x.pc (wireCode x.pc)) :
    ∃ y k, Returned W P x y wireText k (wireTicks m n w)
      (wireWrites r d m n (Spec.svpBits (Rect.computeQuery A D)).length) ∧
      Encoded r d w (Rect.computeQuery A D) y.mem :=
  place (wire_run lay inp rep bound hw dest enc) wire_clean live here

theorem wire_mem {a : ℕ} : a ∈ wireWrites r d m n l ↔
    (20 ≤ a ∧ a < 210 ∧ a ≠ 204) ∨ a = 256 ∨ (236 ≤ a ∧ a < 239) ∨
    (r ≤ a ∧ a < r+count m n) ∨ (d ≤ a ∧ a < d+(1+l)) := by
  simp only [wireWrites, Finset.mem_union, mem_writes, Finset.mem_insert,
    Finset.mem_singleton, OutStream.mem_writes, OutStream.mem_scratch]
  omega

theorem wire_decoder (hr : 256 < r) (hd : 257 < d)
    (fr : SameOutside (wireWrites r d m n l) s u) :
    ∀ a, 210 ≤ a → a < 236 → u a = s a :=
  fun a _ _ => fr a (by rw [wire_mem]; omega)

/-- If the caller reserves wire storage away from the source arrays, both
matrices remain intact at every prefix, for example for reply decoding. -/
theorem wire_input (lay : Layout W p q r m n) (inp : Input p q r e X D s) (hd : 257 < d)
    (left : Disjoint (rg p (m*n)) (rg d (1+l)))
    (right : Disjoint (rg q (n*n)) (rg d (1+l)))
    (fr : SameOutside (wireWrites r d m n l) s u) : Input p q r e X D u := by
  have reg := wire_decoder lay.destHigh hd fr
  refine ⟨⟨(reg 230 (by decide) (by decide)).trans inp.args.rows,
    (reg 231 (by decide) (by decide)).trans inp.args.cols,
    (reg 232 (by decide) (by decide)).trans inp.args.left,
    (reg 233 (by decide) (by decide)).trans inp.args.right,
    (reg 234 (by decide) (by decide)).trans inp.args.dest,
    (reg 235 (by decide) (by decide)).trans inp.args.denom⟩,?_,?_⟩
  · intro i j
    have hr := Finset.disjoint_left.mp lay.leftFree (Edge.row_mem p i j)
    have hw := Finset.disjoint_left.mp left (Edge.row_mem p i j)
    rw [mem_rg] at hr hw
    have := lay.leftHigh
    exact (fr _ (by rw [wire_mem]; omega)).trans (inp.left i j)
  · intro i j
    have hr := Finset.disjoint_left.mp lay.rightFree (Edge.row_mem q i j)
    have hw := Finset.disjoint_left.mp right (Edge.row_mem q i j)
    rw [mem_rg] at hr hw
    have := lay.rightHigh
    exact (fr _ (by rw [wire_mem]; omega)).trans (inp.right i j)

#print axioms wire_placed
#print axioms wire_run
#print axioms wire_input

end CVPRelease.QueryRAM
