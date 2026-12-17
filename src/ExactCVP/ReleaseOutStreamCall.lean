import ExactCVP.ReleaseOutStreamInputs

/-!
# Handoff to the physical input installer

Only the handoff to a guest requires the caller to provide a clean high
bank and its two pointer registers. The encoder itself assumes none of
these conditions. The saved words are identified with the stand-alone
machine's input at every logical offset.
-/

namespace CVPRelease.OutStream

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase.Encoding Pilot.B
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

/-- The part of a guest call's precondition independent of the message. -/
structure Caller (F p : ℕ) (s : State) : Prop where
  live : s.halted = false
  well : WellFormed s
  bank : s.mem 220 = (F : ℤ)
  ptr : s.mem 228 = (p : ℤ)
  clean : Guest.Clean F s.mem

variable {w : Window} {H : Program} {s u : State} {m v : Memory} {t : Text}
  {a p j k F r n : ℕ} {xs : List ℤ} {bs : List Bool}

theorem Result.clean (h : Result m p bs v) (fit : p+1+bs.length ≤ F) (clean : Guest.Clean F m) :
    Guest.Clean F v :=
  fun i hi => (h.unused i (fit.trans hi)).trans (clean i hi)

theorem Result.layout (h : Result m p bs v) (fit : p+1+bs.length ≤ F)
    (bank : m 220 = (F : ℤ)) (ptr : m 228 = (p : ℤ)) : Install.Layout F p bs v := by
  have := h.low
  exact ⟨by omega, by omega, fit, (h.kept 220 (by decide)).trans bank,
    (h.kept 228 (by decide)).trans ptr, h.source⟩

/-- The handoff needs only the actual end to be below the high bank. -/
theorem Placed.start (h : Placed w H s u t p bs j) (call : Caller F p s)
    (fit : p+1+bs.length ≤ F) : BoolCall.Start F p u bs := by
  have l := h.result.layout fit call.bank call.ptr
  exact ⟨h.live, h.well call.well, l.base, l.ptr, l.high, l.low, fit,
    l.source.header, l.source.tags, h.result.clean fit call.clean⟩

/-- A whole reservation below F suffices without knowing the bit count in advance. -/
theorem stream_start (layout : Layout w false a p xs.length k)
    (input : Input s.mem a p xs) (wide : Widths xs k) (width : k ≤ w.width)
    (call : Caller F p s) (space : p+capacity false xs.length k ≤ F)
    (here : At H s.pc (code stream s.pc)) :
    ∃ u, Placed w H s u stream p (encode xs) (cost false xs) ∧
      BoolCall.Start F p u (encode xs) ∧ Input u.mem a p xs ∧ Stopped (a+xs.length) u.mem := by
  obtain ⟨u, h, stopped, saved⟩ := stream_placed layout input wide width call.live here
  have len : 1 + (encode xs).length ≤ capacity false xs.length k := wide.fits false
  exact ⟨u, h, h.start call (by omega), saved, stopped⟩

/-- The same physical source is ready for any guest using the input installer.
The second segment installs all tag and header words and returns a live guest entry. -/
theorem Placed.install (h : Placed w H s u t p bs j) (call : Caller F p s)
    (fit : p+1+bs.length ≤ F) (next : Guest.Placed H u.pc (Install.code u.pc)) :
    ∃ y, Install.Execution H F p u y bs ∧
      run H (j+Install.ticks (bs.length+1)) s = PMF.pure y ∧
      WritePrefix H s (j+Install.ticks (bs.length+1))
        (writes p (1+bs.length) ∪ Install.area F (bs.length+1)) := by
  have st := h.start call fit
  obtain ⟨y, exec⟩ := Install.install next st.live st.well st.bank st.ptr st.high st.low
    st.fits st.header st.tags st.clean
  refine ⟨y, exec, ?_, writePrefix_append h.run_eq
    (writePrefix_mono h.targets Finset.subset_union_left)
    (writePrefix_mono exec.writes Finset.subset_union_right)⟩
  rw [run_add, h.run_eq, PMF.pure_bind, exec.run_eq]

theorem zwt_start (A B C : Spec.Edge n) (ha : Spec.Bounded A) (hb : Spec.Bounded B)
    (hc : Spec.Bounded C) (layout : Layout w false a p (zwtCount n) (zwtWidth n))
    (base : s.mem 202 = (a : ℤ)) (count : s.mem 203 = (zwtCount n : ℤ))
    (dest : s.mem 204 = (p : ℤ)) (data : WordsAt s.mem a (zwtFields A B C))
    (width : zwtWidth n ≤ w.width) (call : Caller F p s)
    (space : p+capacity false (zwtCount n) (zwtWidth n) ≤ F)
    (here : At H s.pc (code stream s.pc)) :
    ∃ u, Placed w H s u stream p (Spec.zwtBits A B C) (cost false (zwtFields A B C)) ∧
      BoolCall.Start F p u (Spec.zwtBits A B C) ∧ Input u.mem a p (zwtFields A B C) ∧
      Stopped (a+zwtCount n) u.mem := by
  rw [← zwt_length A B C] at layout count space ⊢
  exact stream_start layout ⟨base, count, dest, data⟩ (zwt_widths ha hb hc) width call space here

theorem svp_start (B : Spec.Basis r n) (hr : r.size ≤ k) (hn : n.size ≤ k)
    (entries : ∀ i j, (B i j).num.natAbs.size ≤ k ∧ (B i j).den.size ≤ k)
    (layout : Layout w false a p (2+2*(r*n)) k) (base : s.mem 202 = (a : ℤ))
    (count : s.mem 203 = ((2+2*(r*n) : ℕ) : ℤ)) (dest : s.mem 204 = (p : ℤ))
    (data : WordsAt s.mem a (Spec.basisFields B)) (width : k ≤ w.width)
    (call : Caller F p s) (space : p+capacity false (2+2*(r*n)) k ≤ F)
    (here : At H s.pc (code stream s.pc)) :
    ∃ u, Placed w H s u stream p (Spec.svpBits B) (cost false (Spec.basisFields B)) ∧
      BoolCall.Start F p u (Spec.svpBits B) ∧ Input u.mem a p (Spec.basisFields B) ∧
      Stopped (a+(2+2*(r*n))) u.mem := by
  rw [← Wire.basisFields_length B] at layout count space ⊢
  exact stream_start layout ⟨base, count, dest, data⟩
    (basis_widths B hr hn entries) width call space here

/-- A combined prologue for vector-valued solvers. The guest's code begins
immediately after these two fragments, at offset 66. -/
def installCode (pc : ℕ) : Program := code stream pc ++ Install.code (pc+51)

theorem installCode_length (pc : ℕ) : (installCode pc).length = 66 := by
  rw [installCode, List.length_append, code_length]
  rfl

theorem svp_install (B : Spec.Basis r n) (hr : r.size ≤ k) (hn : n.size ≤ k)
    (entries : ∀ i j, (B i j).num.natAbs.size ≤ k ∧ (B i j).den.size ≤ k)
    (layout : Layout w false a p (2+2*(r*n)) k) (base : s.mem 202 = (a : ℤ))
    (count : s.mem 203 = ((2+2*(r*n) : ℕ) : ℤ)) (dest : s.mem 204 = (p : ℤ))
    (data : WordsAt s.mem a (Spec.basisFields B)) (width : k ≤ w.width)
    (call : Caller F p s) (space : p+capacity false (2+2*(r*n)) k ≤ F)
    (here : At H s.pc (installCode s.pc)) :
    ∃ u y, Placed w H s u stream p (Spec.svpBits B) (cost false (Spec.basisFields B)) ∧
      Install.Execution H F p u y (Spec.svpBits B) ∧ y.pc = s.pc+66 ∧
      run H (cost false (Spec.basisFields B) + Install.ticks ((Spec.svpBits B).length+1)) s =
        PMF.pure y ∧
      ∀ i ≤ (Spec.svpBits B).length, y.mem (Guest.data F i) = loadBits (Spec.svpBits B) i := by
  unfold installCode at here
  obtain ⟨u, h, st, _, _⟩ := svp_start B hr hn entries layout base count dest data width
    call space here.left
  have pc : u.pc = s.pc+51 := h.pc
  have next : Guest.Placed H u.pc (Install.code u.pc) := by
    rw [pc]
    have rest := here.right
    rw [code_length] at rest
    exact rest
  obtain ⟨y, exec, path, _⟩ := h.install call st.fits next
  exact ⟨u, y, h, exec, by rw [exec.pc, pc], path, fun i hi => (exec.pair i hi).1⟩

end CVPRelease.OutStream

#print axioms CVPRelease.OutStream.installCode
#print axioms CVPRelease.OutStream.Placed.start
#print axioms CVPRelease.OutStream.Placed.install
#print axioms CVPRelease.OutStream.zwt_start
#print axioms CVPRelease.OutStream.svp_start
#print axioms CVPRelease.OutStream.svp_install
