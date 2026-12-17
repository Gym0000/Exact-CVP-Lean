import ExactCVP.ReleaseForestArgsBatch

/-!
# Composition at the allocation boundary

The initializer writes no payload. A later pass can use its own low scratch
and all memory beginning at 113's returned value. The persistent registers
describe the tree limits and the ordered output. The frame lemma allows
113 itself to advance.
-/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open CVP CVP.IntegerAveraging

variable {x : Args} {old m u : Mem} {B t N : ℕ}

/-- Row-major binary shear and one integer vector per decoded record. -/
def matrixWords {r t : ℕ} (M : BinaryFiber.Maps r t) :=
  rowWords (l := t) (List.ofFn fun k => fun j => ((M k j).val : ℤ))

def markWords {l N : ℕ} (batch : Cover.Batch N l) :=
  rowWords (batch.map fun a => a.value)

theorem matrixWords_length {r t : ℕ} (M : BinaryFiber.Maps r t) :
    (matrixWords M).length = r*t := by rw [matrixWords, rowWords_length, List.length_ofFn]

theorem markWords_length {l N : ℕ} (batch : Cover.Batch N l) :
    (markWords batch).length = batch.length*l := by
  rw [markWords, rowWords_length, List.length_map]

theorem matrixWords_read {p r : ℕ} {M : BinaryFiber.Maps r t}
    (stored : WordsAt m p (matrixWords M)) (k : Fin r) (j : Fin t) :
    m (p + k.val*t + j.val) = ((M k j).val : ℤ) := by
  unfold matrixWords at stored
  have read := rowWords_get stored k.val (by rw [List.length_ofFn]; exact k.isLt) j
  simpa only [List.getElem_ofFn] using read

theorem markWords_read {p l : ℕ} {batch : Cover.Batch N l}
    (stored : WordsAt m p (markWords batch)) (k : Fin batch.length) (j : Fin l) :
    m (p + k.val*l + j.val) = (batch.get k).value j := by
  unfold markWords at stored
  have read := rowWords_get stored k.val (by rw [List.length_map]; exact k.isLt) j
  simpa only [List.getElem_map, List.get_eq_getElem] using read

/-- Every matrix and mark array that the actual tape reader can produce
fits exactly at the indicated two consecutive addresses. The previous
heap and the entire reserved concatenation are below those addresses. -/
theorem Handoff.arrays (h : Handoff x old m)
    (sample : Front.Sampler x.d x.tail x.l B)
    (tape : Front.Bits (Front.totalBits x.d x.tail x.l x.j x.w B x.reps)) :
    ∀ tr ∈ Front.readHistory x.j x.w x.reps sample tape,
      let p := (m 113).toNat
      let a := (matrixWords tr.1).length
      let b := (markWords tr.2).length
      p + a = x.markBase ∧ p + a + b = x.markEnd ∧
        apart x.f (x.slots*x.l) p (a+b) ∧ apart p a (p+a) b ∧
        (∀ i, 256 < i → i < p → m i = old i) := by
  intro tr mem p a b
  have len := (h.toHeader.history sample tape).2 tr mem |>.2.1
  rw [h.records, Int.toNat_natCast] at len
  have ha : a = x.matrixCells := matrixWords_length _
  have hb : b = x.arrivals*x.l := (markWords_length _).trans (congrArg (· * x.l) len)
  have hp : p = x.frontier := by simp only [p, h.free, Int.toNat_natCast]
  rw [hp, ha, hb]
  exact ⟨rfl, rfl, Or.inl le_rfl, Or.inl le_rfl, fun i hi _ => high_frame h.frame i hi⟩

/-- The tree header and the pending concatenation after a generation pass.
The pass may have consumed any temporary data, including the loop registers. -/
structure Pending (x : Args) (old m : Mem) : Prop where
  split : m 100 = x.d
  suffix : m 101 = x.tail
  inner : m 102 = x.j
  records : m 103 = x.arrivals
  limit : m 116 = x.cap
  output : Concat x old [] x.reps m

/-- The precise protection needed from subsequent generation. No constraint
is imposed on scratch values or on the contents of any high address. -/
def GeneratorFrame (x : Args) (E : Finset ℕ) : Prop :=
  ∀ i ∈ E, x.frontier ≤ i ∨ (i ≤ 256 ∧ (i < 100 ∨ 103 < i) ∧ (i < 116 ∨ 119 < i))

theorem Handoff.pending (h : Handoff x old m) {E : Finset ℕ} (fr : SameOutside E m u)
    (safe : GeneratorFrame x E) : Pending x old u := by
  have hi := h.high.trans_le x.front_le
  have regs (i : ℕ) (mem : 100 ≤ i ∧ i ≤ 103 ∨ 116 ≤ i ∧ i ≤ 119) : u i = m i := by
    apply fr
    intro wr
    have := safe i wr
    omega
  refine ⟨(regs _ (by decide)).trans h.split, (regs _ (by decide)).trans h.suffix,
    (regs _ (by decide)).trans h.inner, (regs _ (by decide)).trans h.records,
    (regs _ (by decide)).trans h.limit, h.initial.retain h.high ?_ ?_⟩
  · intro i lo lt
    exact fr i (fun wr => by have := safe i wr; omega)
  · intro i lo le
    exact regs i (by omega)

theorem Pending.tree (h : Pending x old m) (split : Front.Split x.d t x.l)
    (order : Front.Order x.d t x.l) (tr : Front.Run x.d t N x.l) :
    consume m split order tr = Front.runTree split order x.a x.w tr ∧
      (consume m split order tr).length ≤ x.cap := by
  have eq : consume m split order tr = Front.runTree split order x.a x.w tr := by
    simp only [consume, Front.runTree, h.records, h.limit, Int.toNat_natCast]
    rfl
  rw [eq]
  exact ⟨rfl, Front.runTree_length ..⟩

/-- A real second text can be linked in the same window. Its own run
judgment supplies its duration and write restriction. The initializer
contributes exactly the declared schedule and needs no high cells. -/
theorem link {W : Window} {g : Text} {j : ℕ} {E : Finset ℕ} {post : Mem → Prop}
    (room : Room x W) (v : x.Valid) (hf : 256 < x.f) (input : Input x old)
    (safe : GeneratorFrame x E)
    (gen : ∀ m, Handoff x old m → Runs W g m j E post) :
    Runs W (.seq text g) old (ticks x+j) (writes ∪ E)
      (fun z => Pending x old z ∧ post z) := by
  apply (handoff_runs room v hf input).seq
  intro m _ h
  exact (gen m h).result (fun _ fr out => ⟨h.pending fr safe, out⟩)

end CVPRelease.ForestArgs
