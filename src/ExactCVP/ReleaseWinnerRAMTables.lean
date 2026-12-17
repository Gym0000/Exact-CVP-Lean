import ExactCVP.ReleaseWinnerRAMPlaced

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

variable {W : Window} {B : Bases} {u K w k n a : ℕ}
variable {key : Fin u → ℕ} {score : Fin u → ℤ} {i : Fin u}
variable {m v z : Mem}

/-! # Contiguous layouts, row-major tables and bounded offsets from Slots -/

/-- A gapless layout with total length 3*u+3*K. Empty buffers may coincide. -/
def adjacent (p u K : ℕ) : Bases :=
  ⟨p, p+u, p+2*u, p+2*u+K, p+2*u+2*K, p+2*u+3*K⟩

theorem adjacent_layout {p : ℕ} (high : 256 < p) (endAt : p+3*u+3*K ≤ W.hi) :
    Layout W (adjacent p u K) u K := by
  constructor
  · constructor <;> simp only [adjacent] <;> omega
  · constructor <;> simp only [adjacent] <;> omega
  · constructor <;> simp only [adjacent] <;> omega
  · constructor <;> simp only [adjacent] <;> omega
  · constructor <;> simp only [adjacent] <;> omega
  · constructor <;> simp only [adjacent] <;> omega
  · exact Or.inl (by simp [adjacent])
  · exact Or.inl (by simp only [adjacent]; omega)
  · exact Or.inl (by simp only [adjacent]; omega)
  · simp only [Finset.disjoint_left, mem_tables, mem_rg, adjacent]
    intros
    omega
  · simp only [Finset.disjoint_left, mem_rg, mem_buffers, mem_tables, adjacent]
    intros
    omega
  · simp only [Finset.disjoint_left, mem_rg, mem_buffers, mem_tables, adjacent]
    intros
    omega

theorem key_width (lay : Layout W B u K) (fit : Fits K w key score) (i : Fin u) :
    bitCount (key i : ℤ) ≤ addrBits W.hi :=
  Nat.size_le_size ((fit.keyLt i).le.trans lay.last.count)

variable {d T : ℕ}

def flat {α : Type} (X : Fin T → Fin d → α) (j : Fin (T*d)) := X j.divNat j.modNat

theorem flat_at {p : ℕ} {X : Split.IntTable T d} (table : Edge.TableAt m p X)
    (i : Fin (T*d)) : m (p+i.val) = flat X i := by
  have h := table i.divNat i.modNat
  rwa [Nat.add_assoc, Edge.flat_index] at h

/-- The two input streams may be resident rectangular tables. The occurrence ID
is the zero-based row-major offset, including for repeated and signed entries. -/
theorem winnerRAM_tables (lay : Layout W B (T*d) K) (args : Args m B (T*d))
    (X : Fin T → Fin d → ℕ) (Y : Split.IntTable T d)
    (keys : Edge.TableAt m B.keys (fun i j => (X i j : ℤ)))
    (scores : Edge.TableAt m B.scores Y) (bound : ∀ i j, X i j < K)
    (fit : Edge.FitsTable w Y) (hw : w ≤ W.width) :
    Runs W winnerRAM m (ticks (T*d))
      (writes B (flat X) (Winners.ids (flat X) (flat Y)).length)
      (Result m B K (flat X) (flat Y)) :=
  winnerRAM_run lay ⟨args, flat_at keys, flat_at scores⟩
    ⟨fun i => bound i.divNat i.modNat, fun i => fit i.divNat i.modNat⟩ hw

/-- Reindexing by exactly the same equality classes commutes with the
specification at every observed key. -/
theorem scan_reindex {f g : Fin u → ℕ} (same : ∀ i j, f i = f j ↔ g i = g j)
    (score : Fin u → ℤ) (xs : List (Fin u)) (i : Fin u) :
    Winners.scan f score xs (f i) = Winners.scan g score xs (g i) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs r ih =>
    simp only [Winners.scan_snoc, Winners.visit, same, ih]

theorem ids_reindex {f g : Fin u → ℕ} (same : ∀ i j, f i = f j ↔ g i = g j)
    (score : Fin u → ℤ) : Winners.ids f score = Winners.ids g score := by
  have pick : Winners.pick f (Winners.scan f score (List.finRange u)) =
      Winners.pick g (Winners.scan g score (List.finRange u)) := by
    funext i
    rw [Winners.pick, Winners.pick, scan_reindex same]
  simp only [Winners.ids, Winners.pairs, pick]

theorem ids_home (key : Fin u → ℕ) (score : Fin u → ℤ) :
    Winners.ids (Slots.home key) score = Winners.ids key score :=
  ids_reindex (Slots.home_eq_iff key) score

/-- Resident first offsets use a dictionary of length u regardless of the
magnitudes of the original keys. The IDs refer to those original occurrences. -/
theorem winnerRAM_home (lay : Layout W B u u) (args : Args m B u)
    (slots : Pilot.B.KeysAt m B.keys (Slots.home key))
    (values : ∀ i, m (B.scores+i.val) = score i)
    (fit : Edge.Fits w score) (hw : w ≤ W.width) :
    Runs W winnerRAM m (ticks u) (writes B (Slots.home key) (Winners.ids key score).length)
      (fun v => Result m B u (Slots.home key) score v ∧ Stream B (Winners.ids key score) v) := by
  have h := winnerRAM_run lay (show Input B (Slots.home key) score m from ⟨args, slots, values⟩)
    ⟨Slots.home_lt key, fit⟩ hw
  rw [ids_home] at h
  apply h.result
  intro v _ r
  exact ⟨r, by rw [← ids_home]; exact r.stream⟩

theorem winnerRAM_after_slots {src dst : ℕ} {ys : List (Fin u)}
    (lay : Layout W B u u) (args : Args m B u)
    (slots : Slots.Result src dst B.keys key ys m)
    (values : ∀ i, m (B.scores+i.val) = score i) (fit : Edge.Fits w score) (hw : w ≤ W.width) :
    Runs W winnerRAM m (ticks u) (writes B (Slots.home key) (Winners.ids key score).length)
      (fun v => Result m B u (Slots.home key) score v ∧ Stream B (Winners.ids key score) v) :=
  winnerRAM_home lay args slots.stored values fit hw

#print axioms adjacent
#print axioms adjacent_layout
#print axioms winnerRAM_tables
#print axioms ids_home
#print axioms winnerRAM_home
#print axioms winnerRAM_after_slots

end CVPRelease.WinnerRAM
