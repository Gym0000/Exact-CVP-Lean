import ExactCVP.ReleaseParityKeysLayout

/-! # Physical composition with the three winner passes -/

namespace CVPRelease.ParityKeys

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open Edge (RowAt TableAt Fits FitsTable ExactRun Log loopLog loopLog_length Observed)
open ScoreRAM (Traced)
open WinnerRAM (Bases)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

variable {W : Window} {B : Bases} {n p : ℕ} {s a v : Mem}
  {xs : List (Spec.Coeff n)} {score : Fin xs.length → ℤ}

theorem coeff_width (h : FitsTable W.width xs.get) : FitsTable (W.env 0).width xs.get := by
  intro i j
  exact (h i j).trans (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))

/-- Split a frame on a union, including the case of overlapping footprints. -/
theorem split_frame {E F : Finset ℕ} (fr : SameOutside (E ∪ F) s v) :
    ∃ a, SameOutside E s a ∧ SameOutside F a v := by
  refine ⟨s + (v-s).filter (· ∈ E), fun j hj => ?_, fun j hj => ?_⟩
  · simp [hj]
  · by_cases he : j ∈ E
    · simp [he]
    · simpa [Finsupp.filter_apply, he] using fr j (by simp [he, hj])

/-- At every prefix, even the unused dictionary cells and unfilled output
tail agree with the memory from before the packer started. -/
theorem preserved (lay : Layout W p B xs.length n) (hs : Fits W.width score)
    (fr : SameOutside (writes B xs score) s v) :
    WinnerRAM.Preserved B (keys xs) (2^n) (Winners.ids (keys xs) score).length s v := by
  obtain ⟨a, pack, win⟩ := split_frame fr
  have old := WinnerRAM.preserved lay.win (win_fit hs) (WinnerRAM.ids_le ..) win
  have keep (j : ℕ) (hj : j ∈ WinnerRAM.buffers B xs.length (2^n)) : a j = s j := by
    have high := lay.win.high hj
    have free := Finset.disjoint_right.mp lay.win.keysFree hj
    rw [mem_rg] at free
    exact pack _ (by rw [mem_packWrites]; omega)
  constructor
  · intro j hj absent
    obtain ⟨last, winner, best⟩ := old.absent j hj absent
    refine ⟨last.trans (keep _ ?_), winner.trans (keep _ ?_), best.trans (keep _ ?_)⟩ <;>
      rw [WinnerRAM.mem_buffers, WinnerRAM.mem_tables] <;> omega
  · intro j lo hi
    exact (old.tail j lo hi).trans (keep _ (WinnerRAM.mem_buffers.mpr (.inr (by omega))))

/-- Joint postcondition for arbitrary resident integer scores. -/
structure Result (s : Mem) (p : ℕ) (B : Bases) (xs : List (Spec.Coeff n))
    (score : Fin xs.length → ℤ) (v : Mem) : Prop where
  input : Input p B xs score v
  ready : WinnerRAM.Ready B (keys xs) score v
  stream : WinnerRAM.Stream B (Winners.ids (keys xs) score) v
  view : WinnerRAM.readout B v = (Winners.ids (keys xs) score).map (fun i => (i.val : ℤ))
  frame : SameOutside (writes B xs score) s v
  saved : WinnerRAM.Preserved B (keys xs) (2^n) (Winners.ids (keys xs) score).length s v

theorem Result.key_at (r : Result s p B xs score v) (i : Fin xs.length) :
    v (B.keys+i.val) = key (xs.get i) := (r.ready.input.keys i).trans (keys_cast xs i)

theorem Result.count (r : Result s p B xs score v) :
    v 220 = ((Winners.ids (keys xs) score).length : ℤ) := r.stream.count

theorem Result.words (r : Result s p B xs score v) :
    WordsAt v B.out ((Winners.ids (keys xs) score).map fun i => (i.val : ℤ)) := r.stream.words

theorem result_of_winner (lay : Layout W p B xs.length n) (h : Input p B xs score s)
    (hs : Fits W.width score) (pack : SameOutside (packWrites B.keys xs.length) s a)
    (r : WinnerRAM.Result a B (2^n) (keys xs) score v) : Result s p B xs score v := by
  have fr := pack.union_trans r.frame
  exact ⟨h.keep lay (fr.mono (writes_sub hs)), r.ready, r.stream, r.view, fr, preserved lay hs fr⟩

/-- The actual program passes its written key table directly to WinnerRAM.
No hypotheses concern the old contents of writable storage. -/
theorem run (lay : Layout W p B xs.length n) (h : Input p B xs score s)
    (hx : FitsTable W.width xs.get) (hs : Fits W.width score) :
    Runs W text s (ticks xs.length n) (writes B xs score) (Result s p B xs score) := by
  apply (pack_run lay.pack h.pack (coeff_width hx) lay.wide).seq
  intro a fr packed
  have input := h.after_pack lay fr packed
  exact (WinnerRAM.winnerRAM_run lay.win input (win_fit hs) le_rfl).result
    (fun _ _ r => result_of_winner lay h hs fr r)

/-- A physical dictionary lookup gives the last ID and the first minimum of
the entire parity class, including every repeated occurrence. -/
theorem Result.lookup (r : Result s p B xs score v) (i : Fin xs.length) :
    ∃ l w : Fin xs.length,
      v (B.last+keys xs i) = (l.val : ℤ)+1 ∧
      v (B.winner+keys xs i) = (w.val : ℤ) ∧ v (B.best+keys xs i) = score w ∧
      CVP.NearTable.parity (xs.get l) = CVP.NearTable.parity (xs.get i) ∧
      CVP.NearTable.parity (xs.get w) = CVP.NearTable.parity (xs.get i) ∧
      ∀ j, CVP.NearTable.parity (xs.get j) = CVP.NearTable.parity (xs.get i) →
        j ≤ l ∧ score w ≤ score j ∧ (score w = score j → w ≤ j) := by
  obtain ⟨d, scan, _, last, winner, best⟩ := r.ready.dict.lookup i
  obtain ⟨⟨hl, hlast⟩, hw, hwin⟩ := WinnerOrder.full_some _ _ _ _ scan
  refine ⟨d.last, d.winner, last, winner, best, (keys_same xs _ _).mp hl,
    (keys_same xs _ _).mp hw, fun j eq => ?_⟩
  have hj := (keys_same xs _ _).mpr eq
  exact ⟨hlast j hj, hwin j hj⟩

#print axioms coeff_width
#print axioms split_frame
#print axioms Result.key_at
#print axioms Result.count
#print axioms Result.words
#print axioms result_of_winner
#print axioms preserved
#print axioms run
#print axioms Result.lookup

end CVPRelease.ParityKeys
