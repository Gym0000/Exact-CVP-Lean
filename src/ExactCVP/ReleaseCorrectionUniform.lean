import ExactCVP.ReleaseCorrectionRelocate

/-! # Host-independent uniformity of the complete caller -/

namespace CVPRelease.Correction

open LinftySVP.Algorithm (Program State Memory run)
open LinftySVP.Algorithm.Structured (At)
open CVPBase.Distance.Rows (Layout)

variable {m n base cp up cap off : ℕ} {l : Layout} {s : State} {P : Program}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)} {u : Memory}

private theorem put (h : Ready B t c us l base cp up u) (reg : u 28 = ↑cap)
    (lo : 8 ≤ off) (room : base+count us+off < l.coeff) :
    ∃ j out, Uniform (fun _ => part false off) u
      (fun P s => Leg P s false base (count us) cap cp off) j out ∧
      Ready B t c us l base cp up out ∧ out 28 = ↑cap ∧
      out (base+count us+off) = ↑cap ∧
      (∀ i, 30 ≤ i → i ≠ base+count us+off → out i = u i) := by
  have high := h.high
  have low := h.low
  have port : Ports base (count us) cap off false u :=
    ⟨low, h.input.source.header.table, h.input.source.header.length, reg⟩
  obtain ⟨j, out, all⟩ := transfer_addressable port (cp := cp) (by omega)
  obtain ⟨z, eq, hosts⟩ := all ⟨0,u,false,0,0⟩ rfl rfl
  have leg := hosts _ (At.self _)
  subst out
  refine ⟨j, z.mem, all, leg.ready h lo room, ?_, leg.value, ?_⟩
  · exact (leg.kept 28 (by decide) (by decide) (by simp; omega)).trans reg
  · exact fun i hi ne => leg.kept i (by omega) (by omega) ne

/-- The same duration and output memory work for every placement of the
132 instructions. Neither counter in the state needs normalization. -/
theorem caller_addressable (h : Ready B t c us l base cp up u)
    (room : base+count us+9 < l.coeff) (reg : u 28 = ↑cap) :
    ∃ k out, Uniform caller u (fun P s => Called P s B t c us l base cp up cap) k out := by
  have high := h.high
  have low := h.low
  obtain ⟨a, r, prep, ready, reg', saved, _⟩ := put h reg (off := 9) (by decide) room
  obtain ⟨b, v, fill, next, _, fuel, keep⟩ := put ready reg' (off := 8) le_rfl (by omega)
  obtain ⟨d, w, body⟩ := addressable next fuel
  have port : Ports base (count us) cap 9 true w := by
    obtain ⟨z, eq, hosts⟩ := body ⟨0,v,false,0,0⟩ rfl rfl
    have out := (hosts _ (At.self _)).output
    rw [← eq]
    exact ⟨low, out.next.source.header.table, out.next.source.header.length,
      (out.gap (base+count us+9) (Nat.le_add_right ..) room (by unfold count; omega)).trans
        ((keep _ (by omega) (by omega)).trans saved)⟩
  obtain ⟨f, out, last⟩ := transfer_addressable port (cp := cp) (by omega)
  refine ⟨a+b+d+f, out, fun s mem live => ?_⟩
  obtain ⟨x, mx, ax⟩ := prep s mem live
  have first := ax _ (at_pad _ _)
  obtain ⟨y, my, by'⟩ := fill x mx first.live
  have second := by' _ (at_pad _ _)
  obtain ⟨p, mp, dp⟩ := body y my second.live
  have main := dp _ (at_pad _ _)
  obtain ⟨z, mz, fz⟩ := last p mp main.live
  refine ⟨z, mz, fun Q place => ⟨a, x, b, y, d, p, f, rfl, ax Q place.left.left,
    by' Q ?_, dp Q ?_, fz Q ?_⟩⟩
  · rw [first.pc]; exact place.left.right.left
  · rw [second.pc, first.pc]; exact place.left.right.right
  · rw [main.pc, second.pc, first.pc]
    have right := place.right
    rw [List.length_append, once_length] at right
    exact right

/-- Place the same caller at any PC. The tenth word is scratch and
neither it nor the ninth word is read before being written. -/
theorem caller_uniform (live : s.halted = false) (h : Ready B t c us l base cp up s.mem)
    (room : base+count us+9 < l.coeff) (reg : s.mem 28 = ↑cap) :
    ∃ k z, ∀ P, At P s.pc (caller s.pc) → Called P s B t c us l base cp up cap k z := by
  obtain ⟨k, _, all⟩ := caller_addressable h room reg
  obtain ⟨z, _, hosts⟩ := all s rfl live
  exact ⟨k, z, hosts⟩

theorem caller_run (place : At P s.pc (caller s.pc)) (live : s.halted = false)
    (h : Ready B t c us l base cp up s.mem) (room : base+count us+9 < l.coeff)
    (reg : s.mem 28 = ↑cap) : ∃ k z, Called P s B t c us l base cp up cap k z := by
  obtain ⟨k, z, hosts⟩ := caller_uniform live h room reg
  exact ⟨k, z, hosts P place⟩

end CVPRelease.Correction
#print axioms CVPRelease.Correction.caller_addressable
#print axioms CVPRelease.Correction.caller_uniform
