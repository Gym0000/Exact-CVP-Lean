import ExactCVP.ReleaseListHeadersCode

/-! # Independent transfers into the shared low bank -/
namespace CVPRelease.ListHeaders

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Transfers (valid dest src bounded loaded read)
open Edge (ExactRun)

variable {v : Variant} {a : Args} {d : View} {m n : ℕ} {s u : Memory}

theorem independent (v : Variant) : valid (links v) := by
  cases v <;> simp [valid, links, dest, src, slots]

theorem selected (v : Variant) :
    (slots v).base.val ≠ 20 ∧ (slots v).cache.val ≠ 20 ∧
    (slots v).count.val ≠ 20 ∧ (slots v).split.val ≠ 20 ∧ (slots v).exponent.val ≠ 20 := by
  cases v <;> decide

theorem Ports.bound (h : Ports v m n a s) : bounded (links v) (copyWidth m n a) s := by
  obtain ⟨ba, ca, co, sp, ex⟩ := selected v
  simp [bounded, links, src, Transfers.read, ba, ca, co, sp, ex, h.free, h.rows, h.cols, h.wire,
    h.moves, h.count, h.split, h.exponent, h.x, h.y, h.b, h.q, h.cache, h.base]
  simp only [copyWidth, show ∀ i : ℕ, LinftySVP.Algorithm.addressBits i = i.size from fun _ => rfl]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem Ports.copied (h : Ports v m n a s) (l : loaded (links v) s u) :
    Copied m n a u ∧ u 181 = (a.base : ℤ) := by
  obtain ⟨ba, ca, co, sp, ex⟩ := selected v
  simp [loaded, links, dest, src, Transfers.read, ba, ca, co, sp, ex, h.free, h.rows, h.cols, h.wire,
    h.moves, h.count, h.split, h.exponent, h.x, h.y, h.b, h.q, h.cache, h.base] at l
  obtain ⟨f, r, c, p, moves, k, split, exp, x, y, b, q, cache, base⟩ := l
  exact ⟨⟨f, r, c, p, moves, k, split, exp, x, y, b, q, cache⟩, base⟩

/-- The zero used in the last addition survives the whole transfer list.
No hypothesis concerns its entry value or the old destination contents. -/
theorem transfer_zero {xs : List Transfers.Link} {w : ℕ}
    (ok : valid xs) (fit : bounded xs w s) :
    ∃ u, ScheduleRAM.Checked w (Transfers.ops xs) s u (Transfers.touched xs) ∧
      loaded xs s u ∧ u 20 = 0 := by
  let z := s.update 20 0
  have init : ScheduleRAM.Checked w [.const ⟨20,by decide⟩ 0] s z (Transfers.touched xs) := by
    constructor
    · simp [safeBlock, safeOp, Named.Op.lower, instruction, operands, memoryAddresses, ScheduleRAM.window]
    · simp [writesIn, Named.Op.lower, writeAddress, Transfers.touched]
    · rfl
  have eq (i : ℕ) : z i = read s i := by simp [z, Transfers.read, Finsupp.update_apply]
  have zero : z 20 = 0 := by simp [z]
  obtain ⟨u, seq, values⟩ := Transfers.sequence (w := w) ok zero
    (fun i hi => by rw [eq]; exact fit i hi)
  exact ⟨u, init.append (seq.enlarge (Finset.subset_insert ..)),
    fun i hi => (values i hi).trans (eq _),
    (seq.frame _ (by rw [Transfers.writes, List.mem_toFinset]; exact ok.1)).trans zero⟩

structure Start (m n : ℕ) (a : Args) (s : Memory) : Prop where
  copied : Copied m n a s
  base : s 181 = (a.base : ℤ)
  zero : s 20 = 0

theorem copy_exact (d : View) (h : Ports v m n a s) (high : 265 ≤ a.F) :
    ∃ u, ExactRun (window m n a d) (block (copyOps v)) s u 15 copyWrites ∧ Start m n a u := by
  obtain ⟨u, ok, readback, zero⟩ := transfer_zero (independent v) h.bound
  obtain ⟨c, base⟩ := h.copied readback
  have small := ok.exactRun (n := 15) rfl
  have sub : Transfers.touched (links v) ⊆ copyWrites := by cases v <;> decide
  exact ⟨u, WarmClear.Caches.widen (small.enlarge sub) (show 258 ≤ a.F by omega)
    (show copyWidth m n a ≤ width m n a d by unfold width; omega), c, base, zero⟩

theorem Source.keep (h : Source v m n a d s) (fr : SameOutside copyWrites s u) :
    Source v m n a d u := by
  have hi (i : ℕ) (lo : 189 ≤ i) : u i = s i :=
    fr _ (by simp only [copyWrites, Finset.mem_insert, Finset.mem_singleton]; omega)
  have warm (old : Warm m n a d s) : Warm m n a d u := by
    have := old.low
    exact ⟨old.low, old.room, (hi (WarmClear.scaleAt a.base m n) (by
      unfold WarmClear.scaleAt WarmClear.gramBase WarmClear.scoreBase; omega)).trans old.scale, old.layout⟩
  cases v
  · change Direct a d s at h
    exact ⟨h.matrix, (hi _ (by decide)).trans h.target, (hi _ (by decide)).trans h.columns,
      (hi _ (by decide)).trans h.scale⟩
  · exact warm h
  · exact warm h

#print axioms copyOps
#print axioms independent
#print axioms copy_exact
#print axioms Source.keep
end CVPRelease.ListHeaders
