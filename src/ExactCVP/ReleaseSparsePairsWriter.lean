import ExactCVP.ReleaseSparsePairsCode

/-! # A forward writer with one store per iteration and exact access logs -/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits RowAt ExactRun Observed Log loopLog)
open ScoreRAM (Traced)

open Chunks (blockLog indirect)

def temps := rg 42 8
def loopLow : Finset ℕ := rg 41 9 ∪ {52,53,256}
def loopWrites (p d : ℕ) := loopLow ∪ rg p d

theorem mem_temps {a : ℕ} : a ∈ temps ↔ 42 ≤ a ∧ a < 50 := mem_rg
theorem mem_loopLow {a : ℕ} :
    a ∈ loopLow ↔ (41 ≤ a ∧ a < 50) ∨ a = 52 ∨ a = 53 ∨ a = 256 := by
  simp only [loopLow, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]

theorem mem_loopWrites {p d a : ℕ} :
    a ∈ loopWrites p d ↔ ((41 ≤ a ∧ a < 50) ∨ a = 52 ∨ a = 53 ∨ a = 256) ∨
      (p ≤ a ∧ a < p+d) := by
  rw [loopWrites, Finset.mem_union, mem_loopLow, mem_rg]

theorem temps_sub : temps ⊆ loopLow := by
  intro a ha
  rw [mem_temps] at ha
  rw [mem_loopLow]
  omega

variable {W : Window} {s y s₀ : LinftySVP.Algorithm.Memory} {p d k j t : ℕ}
  {f : Fin d → ℤ} {word : Text} {log : Fin d → Log}

/-- The remaining length, zero-based flat index and absolute cursor. -/
structure Cursor (p k j : ℕ) (s : LinftySVP.Algorithm.Memory) : Prop where
  one : s 40 = 1
  count : s 41 = (k : ℤ)
  index : s 52 = (j : ℤ)
  dest : s 53 = ((p+j : ℕ) : ℤ)

theorem Cursor.keep (c : Cursor p k j s) (fr : SameOutside temps s y) : Cursor p k j y :=
  ⟨(fr 40 (by decide)).trans c.one, (fr 41 (by decide)).trans c.count,
    (fr 52 (by decide)).trans c.index, (fr 53 (by decide)).trans c.dest⟩

def putLog (a : ℕ) (z : ℤ) : Log := [some (.write a z), none, none, none]

theorem put_exact {z : ℤ} (high : 258 ≤ p) (endp : p+j < W.hi) (hk : k < W.hi)
    (c : Cursor p (k+1) j s) (val : s 42 = z) (wz : LinftySVP.Algorithm.bits z ≤ (W.env 0).width) :
    ∃ y, Traced W (block putOps) s y 4 (insert (p+j) loopLow) (putLog (p+j) z) ∧
      Cursor p k (j+1) y ∧ y (p+j) = z := by
  have wa : LinftySVP.Algorithm.bits ((p : ℤ)+j) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word endp.le
  have wk : LinftySVP.Algorithm.bits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word hk
  have wj : LinftySVP.Algorithm.addressBits j ≤ (W.env 0).width := address_word (by omega)
  have one : LinftySVP.Algorithm.bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have eff : ((p : ℤ)+j).toNat = p+j := by omega
  have ne40 : 40 ≠ p+j := by omega
  have ne41 : 41 ≠ p+j := by omega
  have ne52 : 52 ≠ p+j := by omega
  have ne53 : 53 ≠ p+j := by omega
  have safe : safeBlock W putOps s := by
    simp [putOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, c.one, c.index, c.dest, c.count, val, eff,
      ne40, ne41, ne52, ne53, wa, wk, wj, one, wz]
    omega
  have writes : writesIn (insert (p+j) loopLow) putOps s := by
    simp [putOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress,
      mem_loopLow, c.dest, eff]
  refine ⟨_, ⟨ExactRun.ofBlock putOps safe writes, rfl, ?_⟩, ?_, ?_⟩
  · apply Observed.ops _ (by simp [putOps, Named.Op.lower])
    simp [putOps, putLog, blockLog, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      indirect, c.dest, val, eff]
  · constructor <;> simp [putOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply,
      c.one, c.count, c.index, c.dest, eff, ne40, ne41, ne52, ne53, add_assoc]
  · simp [putOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, c.dest, eff, val,
      Ne.symm ne41, Ne.symm ne52, Ne.symm ne53]

/-- The initial memory is retained outside the loop footprint. The completed
prefix is protected even though every remaining output word is arbitrary. -/
structure Filling (s₀ : LinftySVP.Algorithm.Memory) (p : ℕ) (f : Fin d → ℤ) (k : ℕ)
    (s : LinftySVP.Algorithm.Memory) : Prop where
  frame : SameOutside (loopWrites p d) s₀ s
  cursor : Cursor p k (d-k) s
  done : ∀ i : Fin d, i.val < d-k → s (p+i.val) = f i

theorem Filling.control (h : Filling s₀ p f k s) (high : 258 ≤ p) :
    Filling s₀ p f k (s.update ctl 1) := by
  have eq : ctl = 256 := rfl
  refine ⟨h.frame.update (Finset.mem_union_left _ (by decide : ctl ∈ loopLow)) 1, ?_, ?_⟩
  · constructor <;> simp [Finsupp.update_apply, eq, h.cursor.count, h.cursor.one,
      h.cursor.index, h.cursor.dest]
  · intro i hi
    have ne : p+i.val ≠ ctl := by omega
    simp [Finsupp.update_apply, ne, h.done i hi]

/-- The word-producing block has eight temporaries but cannot change the
iteration registers or any high word. Its specification is relative to entry. -/
def Produces (W : Window) (word : Text) (t p : ℕ) (f : Fin d → ℤ) (log : Fin d → Log)
    (s₀ : LinftySVP.Algorithm.Memory) : Prop :=
  ∀ (i : Fin d) (s : LinftySVP.Algorithm.Memory), SameOutside (loopWrites p d) s₀ s →
    s 52 = (i.val : ℤ) → ∃ y, Traced W word s y t temps (log i) ∧ y 42 = f i

def roundLog (p : ℕ) (f : Fin d → ℤ) (log : Fin d → Log) (k : Fin d) : Log :=
  log k.rev ++ putLog (p+k.rev.val) (f k.rev)

def writerLog (p : ℕ) (f : Fin d → ℤ) (log : Fin d → Log) :=
  loopLog (roundLog p f log) d le_rfl

theorem writer_step (high : 258 ≤ p) (finish : p+d ≤ W.hi)
    (fit : Fits (W.env 0).width f) (make : Produces W word t p f log s₀)
    (k : Fin d) (h : Filling s₀ p f (k.val+1) s) :
    ∃ y, Traced W (.seq word (block putOps)) s y (t+4) (loopWrites p d) (roundLog p f log k) ∧
      Filling s₀ p f k.val y := by
  have idx : k.rev.val = d-(k.val+1) := by simp [Fin.rev]
  have next : k.rev.val+1 = d-k.val := by omega
  have cur := h.cursor
  rw [← idx] at cur
  obtain ⟨a, produce, val⟩ := make k.rev s h.frame cur.index
  obtain ⟨b, put, live, stored⟩ := put_exact high (by omega) (by omega)
    (cur.keep produce.frame) val (fit k.rev)
  have sub : insert (p+k.rev.val) loopLow ⊆ loopWrites p d := by
    apply Finset.insert_subset
    · exact Finset.mem_union_right _ (mem_rg.mpr (by omega))
    · exact Finset.subset_union_left
  have path := (produce.enlarge (temps_sub.trans (Finset.subset_insert ..))).seq put
  have full := path.enlarge sub
  refine ⟨b, full, h.frame.trans full.frame, next ▸ live, ?_⟩
  intro i hi
  by_cases eq : i = k.rev
  · subst i
    exact stored
  have ne : i.val ≠ k.rev.val := mt Fin.ext eq
  have free : p+i.val ∉ insert (p+k.rev.val) loopLow := by
    rw [Finset.mem_insert, mem_loopLow]
    omega
  exact (path.frame _ free).trans (h.done i (by omega))

theorem writer_exact (high : 258 ≤ p) (finish : p+d ≤ W.hi)
    (fit : Fits (W.env 0).width f) (make : Produces W word t p f log s)
    (len : ∀ i, (log i).length = t) (init : Cursor p d 0 s) :
    ∃ y, Traced W (writer word) s y (writerTicks d t) (loopWrites p d) (writerLog p f log) ∧
      Cursor p 0 d y ∧ RowAt y p f ∧ y ctl = 1 := by
  have start : Filling s p f d s := by
    refine ⟨SameOutside.refl _ _, by simpa only [Nat.sub_self] using init, ?_⟩
    intro i hi
    omega
  have room : ctl < W.hi := by change 256 < W.hi; omega
  have lengths (k : Fin d) : (roundLog p f log k).length = t+4 := by
    rw [roundLog, List.length_append, len]
    rfl
  obtain ⟨y, loop, h, last⟩ := Traced.countdown (reg := 41) (b := .seq word (block putOps))
    (I := Filling s p f) (E := loopWrites p d) room
    (Finset.mem_union_left _ (by decide : ctl ∈ loopLow)) (by omega) lengths
    (fun _ _ inv => inv.cursor.count) (fun _ _ inv => inv.control high)
    (fun i _ inv => writer_step high finish fit make i inv) start
  exact ⟨y, loop, h.cursor, fun i => h.done i i.isLt, last⟩

theorem writer_order (p : ℕ) (f : Fin d → ℤ) (log : Fin d → Log)
    (no : ∀ i, ScoreRAM.stores (log i) = []) :
    ScoreRAM.stores (writerLog p f log) = List.ofFn (fun i => (p+i.val,f i)) := by
  have each (k : Fin d) : ScoreRAM.stores (roundLog p f log k) = [(p+k.rev.val,f k.rev)] := by
    rw [roundLog, ScoreRAM.stores_append, no]
    rfl
  rw [writerLog, ScoreRAM.loop_stores (fun k : Fin d => (p+k.rev.val,f k.rev)) each]
  apply congrArg List.ofFn
  funext i
  rw [show (i.rev.castLE (le_refl d)).rev = i from Fin.rev_rev i]

#print axioms writer_exact
#print axioms writer_order

end CVPRelease.SparsePairs
