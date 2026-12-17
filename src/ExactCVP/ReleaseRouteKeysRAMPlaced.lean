import ExactCVP.ReleaseRouteKeysRAMCost

/-! # Placement in arbitrary caller text and protection at every clock -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

open Slots (Exact)

open LinftySVP.Algorithm renaming State → CPU, Program → Image, Instr → Opcode,
  run → execute, step → machineStep, instructionCost → tariff
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {P : Image} {s z : CPU} {a : Table} {W : Window} {i : Fin a.u}
    {m v : Mem} {k L : ℕ} {t : Text} {E : Finset ℕ} {Q : Mem → Prop}

theorem row_size : (lowered row).size = 150 := rfl
theorem loop_size : (lowered loop).size = 155 := rfl

theorem targets_card (l : Layout a W) : (targets a).card = a.n + 2*a.u := by
  rw [targets,Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨l.tmpFlags,l.outputs⟩),
    Finset.card_union_of_disjoint l.tmpKeys]
  simp [rg,Nat.card_Ico,two_mul,Nat.add_assoc]

theorem high_cells (l : Layout a W) : (writes a).filter (fun p => 256 < p) = targets a := by
  ext p
  rw [Finset.mem_filter,writes,Finset.mem_union]
  constructor
  · rintro ⟨h,hp⟩
    exact h.resolve_left (by rw [mem_regs]; omega)
  · exact fun h => ⟨.inr h,l.target_high h⟩

structure Preserved (a : Table) (m v : Mem) : Prop where
  frame : SameOutside (writes a) m v
  input : Input a v
  bank : ∀ p, 100 ≤ p → p < 120 → v p = m p
  high : ∀ p, 256 < p → p ∉ targets a → v p = m p
  buffers : ∀ p ∈ sources a, v p = m p

theorem preserved (l : Layout a W) (h : Input a m) (fr : SameOutside (writes a) m v) :
    Preserved a m v := by
  refine ⟨fr,h.keep l fr,fun _ lo hi => fr _ (l.bank lo hi),?_,fun _ hp => fr _ (l.protect hp)⟩
  intro p hp free
  exact fr p (fun hit => free ((high_cells l) ▸ Finset.mem_filter.mpr ⟨hit,hp⟩))

/-- The ordinary window and the required data envelope certify the very same
return state and physical clock. This allows the caller to reserve extra bits. -/
private theorem place_both (wide : Exact W t s.mem k E Q) (small : Exact (tight W a) t s.mem k E Q)
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered t) s.pc))
    (limit : s.pc+(lowered t).size ≤ L) :
    ∃ z, Groups.Returned W L P s t k E Q z k ∧ Paid P s z k ∧
      z.time ≤ s.time + (tight W a).unit L * k := by
  obtain ⟨z,r⟩ := wide.placed live placed limit
  obtain ⟨v,hv⟩ := small.placed live placed limit
  have same : z = v := (PMF.mem_support_pure_iff _ _).mp (by
    rw [← hv.span.run,r.span.run]
    simp)
  exact ⟨z,r,paid_of_run r.span.run r.live,same.symm ▸ hv.time⟩

structure RowPlaced (W : Window) (P : Image) (s : CPU) (a : Table) (i : Fin a.u)
    (z : CPU) : Prop where
  returned : Groups.Returned W (s.pc+150) P s row a.priceRow (touch a i)
    (Cursor a i.val) z a.priceRow
  charges : Paid P s z a.priceRow
  time : z.time ≤ s.time +
    rowCharge a.n a.j a.coeffBits a.pathBits (addrBits (max W.hi (s.pc+150)))
  saved : ∀ j ≤ a.priceRow, ∀ v ∈ (execute P j s).support,
    Preserved a s.mem v.mem ∧ ∀ t : Fin a.u, i.val < t.val → Written a t v.mem

theorem row_placed (l : Layout a W) (h : Cursor a (i.val+1) s.mem)
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered row) s.pc)) :
    ∃ z, RowPlaced W P s a i z := by
  obtain ⟨z,ret,cost,tm⟩ := place_both (visit_exact (i := i) l h) (visit_exact l.tighten h)
    live placed (L := s.pc+150) (by rw [row_size])
  refine ⟨z,ret,cost,tm.trans (Nat.add_le_add_left (rowCharge_le ..) _),?_⟩
  intro j hj v hv
  have f := ret.writes.frame j hj v hv
  exact ⟨preserved l h.live.input (f.mono touch_sub),
    fun t ht => (h.done t ht).keep f (l.outside_touch ht.ne)⟩

structure Placed (W : Window) (P : Image) (s : CPU) (a : Table) (z : CPU) : Prop where
  returned : Groups.Returned W (s.pc+195) P s text a.clock (writes a) (Result a) z a.clock
  charges : Paid P s z a.clock
  time : z.time ≤ s.time +
    charge a.u a.n a.j a.coeffBits a.pathBits (addrBits (max W.hi (s.pc+195)))
  saved : ∀ j ≤ a.clock, ∀ v ∈ (execute P j s).support, Preserved a s.mem v.mem
  high : ((writes a).filter (fun p => 256 < p)).card = a.n + 2*a.u

/-- There are no assumptions on code before entry, code after return, the
initial time, the peak counter or the contents of the volatile regions. -/
theorem table_placed (l : Layout a W) (h : Input a s.mem) (live : s.halted = false)
    (placed : At P s.pc (code s.pc)) : ∃ z, Placed W P s a z := by
  obtain ⟨z,ret,cost,tm⟩ := place_both (table_exact l h) (table_exact l.tighten h)
    live placed (L := s.pc+195) (by rw [text_size])
  exact ⟨z,ret,cost,tm.trans (Nat.add_le_add_left (charge_le ..) _),
    fun j hj v hv => preserved l h (ret.writes.frame j hj v hv),
    by rw [high_cells l,targets_card l]⟩

/-- A shorter projection for clients that use the raw machine relation. -/
theorem Placed.execution (r : Placed W P s a z) :
    execute P a.clock s = PMF.pure z ∧ z.pc = s.pc+195 ∧ z.halted = false ∧
    Result a z.mem ∧ SameOutside (writes a) s.mem z.mem ∧
    PrefixIn text s.mem a.clock (writes a) ∧ WritePrefix P s a.clock (writes a) ∧
    LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s a.clock W.hi (W.env (s.pc+195)).width :=
  ⟨r.returned.span.run,by rw [r.returned.pc,text_size],r.returned.live,r.returned.value,
    r.returned.frame,r.returned.prefixIn,r.returned.writes,r.returned.span.prefix⟩

end CVPRelease.RouteKeysRAM
