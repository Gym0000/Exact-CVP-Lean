import ExactCVP.ReleasePublicCopyStream
import ExactCVP.ReleaseAssembly

/-!
# A single physical writeback for success and failure

Register 200 is a one-word selector. Zero means failure. One means that the
coefficient array is ready, including the case of zero coefficients. Only
the success branch reads 202, 203 or any coefficient word. Both branches
reach the same copy loop and the same halt.
-/

namespace CVPRelease.PublicCopy

open LinftySVP.Algorithm (Program State Memory run bits addressBits loadBits init WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered.Main (Text lowered Window ctl)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (Runs)
open RSA.RAM.Lib.Build (Trace)
open RSA.Machine.Primitives

/-- This branch is resolved by a real signed test in the fixed host. -/
def choose : Text := .ifPos r[200] OutStream.answer OutStream.failure

def writebackText : Text := combined choose

def writebackCode := link choose

theorem choose_size : (lowered choose).size = 62 := rfl

theorem writeback_length (pc : ℕ) : (writebackCode pc).length = 120 := by
  rw [writebackCode, link_length, choose_size]

theorem writeback_clean : coinFree (lowered writebackText) = true := rfl

/-- Exact count through the encoder, including the dispatch and join. -/
def encodeTicks {n : ℕ} : Option (Spec.Coeff n) → ℕ
  | none => 8
  | some x => 1 + OutStream.cost true (List.ofFn x)

/-- Data read by the conditional encoder. Its failure constructor does not
mention any array, count or array base. -/
inductive Resident (w : Window) (m : Memory) (p : ℕ) {n : ℕ} : Option (Spec.Coeff n) → Prop
  | failure (flag : m 200 = 0) : Resident w m p none
  | answer (x : Spec.Coeff n) (a : ℕ) (flag : m 200 = 1)
      (above : 257 < a) (fits : a+n ≤ w.hi)
      (disjoint : Disjoint (rg a n) (rg p (1+(Spec.answer x).length)))
      (base : m 202 = (a : ℤ)) (count : m 203 = (n : ℤ))
      (data : ∀ i, m (a+i.val) = x i) (wide : ∀ i, bits (x i) ≤ (w.env 0).width) :
      Resident w m p (some x)

/-- The buffer may contain arbitrary old words. Its size and the upper bound
on word widths are parameters of the proof only. -/
structure Ready (w : Window) (m : Memory) (p : ℕ) {n : ℕ} (y : Option (Spec.Coeff n)) : Prop where
  ptr : m 204 = (p : ℤ)
  above : 257 < p
  fits : p+1+(Assembly.writeback y).length ≤ w.hi
  sep : (Assembly.writeback y).length+1 ≤ p
  resident : Resident w m p y

variable {H : Program} {s z : State} {w : Window} {a n k p : ℕ}
  {m : Memory} {y : Option (Spec.Coeff n)}

theorem Ready.failure (n : ℕ) (above : 257 < p) (fits : p+2 ≤ w.hi)
    (ptr : m 204 = (p : ℤ)) (flag : m 200 = 0) : Ready (n := n) w m p none :=
  ⟨ptr, above, fits, by change 2 ≤ p; omega, .failure flag⟩

theorem Ready.answer (x : Spec.Coeff n) (layout : OutStream.Layout w true a p n k)
    (space : OutStream.capacity true n k ≤ p)
    (base : m 202 = (a : ℤ)) (count : m 203 = (n : ℤ)) (ptr : m 204 = (p : ℤ))
    (flag : m 200 = 1) (data : ∀ i, m (a+i.val) = x i)
    (wide : ∀ i, bits (x i) ≤ k) (width : k ≤ w.width) : Ready w m p (some x) := by
  have len : OutStream.Layout w true a p (List.ofFn x).length k := by rwa [List.length_ofFn]
  have widths := OutStream.widths_ofFn wide
  have disj := len.disjoint widths
  rw [List.length_ofFn] at disj
  have cap : 1+(Spec.answer x).length ≤ OutStream.capacity true (List.ofFn x).length k :=
    widths.fits true
  rw [List.length_ofFn] at cap
  exact ⟨ptr, layout.dstLow, len.fits widths, by change (Spec.answer x).length+1 ≤ p; omega,
    .answer x a flag layout.srcLow layout.srcHi disj base count data
      (fun i => RSA.RAM.Lib.Compose.data_word ((wide i).trans width))⟩

theorem Ready.stage (h : Ready w m p y) :
    Stage w choose m p (Assembly.writeback y) (encodeTicks y) := by
  obtain ⟨ptr, above, fits, sep, res⟩ := h
  have room : ctl < w.hi := by change 256 < w.hi; omega
  cases res with
  | answer x a flag lo hi disj base count data wide =>
    obtain ⟨u, path, out⟩ := answer_stage x lo above hi fits disj base count ptr data wide
    have word : bits (m 200) ≤ (w.env 0).width := by rw [flag]; exact Writer.word_one w
    exact ⟨u, RSA.RAM.Lib.Build.Trace.ifPos (r := r[200]) (show 0 < m 200 by omega)
      room word path, out⟩
  | failure flag =>
    obtain ⟨u, path, out⟩ := failure_stage (w := w) above fits ptr
    have word : bits (m 200) ≤ (w.env 0).width := by rw [flag]; exact Nat.zero_le _
    have branch := RSA.RAM.Lib.Build.Trace.ifNonpos (r := r[200]) (a := OutStream.answer)
      (show ¬0 < m 200 by omega) room word (OutStream.ctl_mem ..) path
    refine ⟨_, branch, above, (OutStream.transfer_keep _ (by omega)).trans out.header,
      ?_, (OutStream.transfer_keep _ (by decide)).trans out.cursor, branch.frame⟩
    exact fun i => (OutStream.transfer_keep _ (by omega)).trans (out.tags i)

/-- Closed structured text with write prefix through the last public load. -/
theorem writeback_runs (h : Ready w m p y) :
    Runs w writebackText m (encodeTicks y + ticks (Assembly.writeback y).length)
      (totalWrites p (Assembly.writeback y).length)
      (fun u => Spec.Stores u (Assembly.writeback y) ∧
        Spec.Stores (OutStream.bufferView p u) (Assembly.writeback y) ∧
        ∀ a ≥ p+(Assembly.writeback y).length+1, u a = m a) :=
  h.stage.runs h.ptr h.sep (by have := h.fits; omega)

/-- One fixed program image for both replies and all ranks, with the status
selected by the caller in RAM. -/
theorem writeback_placed (h : Ready w s.mem p y) (live : s.halted = false)
    (here : At H s.pc (writebackCode s.pc)) :
    ∃ z, Delivery w H s z choose p (Assembly.writeback y) (encodeTicks y) :=
  h.stage.deliver h.ptr h.sep live here

end CVPRelease.PublicCopy

#print axioms CVPRelease.PublicCopy.choose
#print axioms CVPRelease.PublicCopy.writebackText
#print axioms CVPRelease.PublicCopy.writebackCode
#print axioms CVPRelease.PublicCopy.Ready.stage
#print axioms CVPRelease.PublicCopy.writeback_runs
#print axioms CVPRelease.PublicCopy.writeback_placed
