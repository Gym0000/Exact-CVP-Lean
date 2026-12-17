import ExactCVP.ReleaseAuxFinishCaller

/-! The footprint counts the scratch register only once. The variable
part depends on live row counts. No bound on old, unchanged cells is
needed to control the additional sparse space. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)

open TabAllocate (top capacity address wordLimit transient)
open TabSelect (digits)
open LinftySVP.Algorithm (space)
open TableRows (distinct)

/-- Bit length allowance for every possible cursor at the loop exit. -/
def cursorBits (t : Batch) (step : ℕ) :=
  digits t.base + digits t.slots + digits t.n + digits t.count + digits step + 2

theorem last_bits (t : Batch) (step : ℕ) : (t.last step).size ≤ cursorBits t step := by
  have := TrimRAM.size_sum t.start (t.count*step)
  have := TrimRAM.size_sum t.base (t.slots*t.n)
  have := TrimRAM.size_prod t.slots t.n
  have := TrimRAM.size_prod t.count step
  simp only [Batch.last,Batch.start,cursorBits,TabSelect.digits_eq] at *
  omega

/-- Parameters bm, bl, bu, bc, bp are lengths, respectively of the
dimensions, live count, cursor and PC. No pointer value occurs here. -/
def poly (m l w bm bl bu bc bp : ℕ) :=
  TabSelect.tickPrice l w bm bl bu (bc+bp+5*bu+2*bl+16) * rate m l w bu

theorem clock_poly {G bc : ℕ} (pc m l u w : ℕ) (hg : G.size ≤ bc) :
    clock G pc m l u w ≤ (u+1)*poly m l w m.size l.size u.size bc pc.size := by
  have ad : address G (pc+24) l u ≤ bc+pc.size+5*u.size+2*l.size+16 := by
    have := TrimRAM.size_sum pc 24
    have : Nat.size 24 = 5 := by decide
    simp only [address,TabSelect.digits_eq]
    omega
  apply (TabSelect.cost_mono ad m l u w (rate m l w (digits u))).trans
  rw [TabSelect.bitCost,poly,TabSelect.digits_eq,TabSelect.digits_eq,TabSelect.digits_eq,
    Nat.mul_left_comm]

theorem completion_poly (t : Batch) (step pc m w : ℕ) :
    completionCost t step pc m w ≤
      (t.slots+1)*poly m t.n w m.size t.n.size t.slots.size (cursorBits t step) pc.size :=
  clock_poly _ _ _ _ _ (last_bits ..)

theorem init_card {F : ℕ} (h : 265 ≤ F) : (initWrites F).card = 17 := by
  have eq : initWrites F = repackWrites ∪ rg F 8 := by
    ext j
    simp only [initWrites,touched,Finset.mem_union,Finset.mem_insert]
    have : 20 ∈ repackWrites := by decide
    by_cases k : j = 20
    · subst j; simp [this]
    · simp [k,or_comm]
  rw [eq,TabSelect.card_append,show repackWrites.card = 9 by decide]
  intro j hj
  simp only [repackWrites,Finset.mem_insert,Finset.mem_singleton] at hj
  omega

variable {m l F G i step j : ℕ} {P : Program} {s a b z : State} {old : Memory}

def extra (H d k : ℕ) := k * (addressBits H + d + 1)

theorem Initialized.spaceTrace {D : Problem m l} (h : Initialized P D F i s a) :
    let L := extra (F+8) (2*initLimit F s.pc l i (D.width [])+1) 17
    ∀ k ≤ 34, ∀ v ∈ (run P k s).support,
      space v.mem ≤ space s.mem + L ∧ v.peak ≤ max s.peak (space s.mem + L) := by
  have high := h.post.saved.high
  have cap (q : ℕ) (hq : q ∈ initWrites F) : q ≤ F+8 := by
    simp only [initWrites,touched,repackWrites,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton,mem_rg] at hq
    omega
  intro L k le v hv
  have mem := h.trace.storage h.written cap le hv
  have peak := h.trace.peak h.written cap le hv
  rw [init_card high] at mem peak
  exact ⟨mem,peak⟩

theorem writes_extent (D : Problem m l) (base : ℕ) (xs : List (Coeff l)) (hi : 265 ≤ G) :
    (D.writes base G xs).card =
      70 + 3*xs.length + (distinct xs).length*l + (D.select xs).length*l ∧
    (D.writes base G xs).card ≤ 70 + capacity xs.length l ∧
    ∀ q ∈ D.writes base G xs, q ≤ top G xs.length l := by
  let E := TabAllocate.footprint (D.bases base G) xs.length l (distinct xs).length (D.select xs).length
  have hk := TabSelect.distinct_le xs
  have hr := TabSelect.answer_le D.c D.A D.t D.qSq xs
  have hit : 20 ∈ E := by
    unfold E
    rw [TabAllocate.footprint_eq _ _ _ hk]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (by decide +kernel : 20 ∈ TabAllocate.regs)))
  have eq : D.writes base G xs = rg 140 8 ∪ E := by
    ext q
    change q ∈ touched 140 8 ∪ E ↔ _
    simp only [touched,Finset.mem_union,Finset.mem_insert]
    by_cases k : q = 20
    · subst q; simp [hit]
    · simp [k]
  have dis : Disjoint (rg 140 8) E := by
    apply Finset.disjoint_left.mpr
    intro q h mem
    rw [mem_rg] at h
    rcases TabAllocate.location hk hr mem with low | buf
    · rcases Finset.mem_union.mp low with pre | sel
      · rw [TabAllocate.mem_prepWrites] at pre; omega
      · have := TabAllocate.selector_gap sel; omega
    · simp only [Problem.bases] at buf
      omega
  have card := TabAllocate.footprint_card (D := D.bases base G) hi hk l (D.select xs).length
  have bound := TabAllocate.footprint_bound (D := D.bases base G) hi hk hr l
  have card8 : (rg 140 8).card = 8 := by decide
  rw [eq,Finset.card_union_of_disjoint dis,card8]
  refine ⟨?_,?_,?_⟩
  · unfold E
    rw [card]
    omega
  · exact (Nat.add_le_add_left bound 8).trans (by omega)
  · intro q hq
    rw [TabAllocate.top_eq]
    rcases Finset.mem_union.mp hq with low | high
    · rw [mem_rg] at low; omega
    rcases TabAllocate.location hk hr high with low | buf
    · have := TabAllocate.regs_low low; omega
    · rw [← TabAllocate.top_eq]; exact buf.2.le

variable {t : Batch} {D : Problem m t.n} {xs : List t.Row}

/-- Operand widths, changed values, sparse space and peak on every prefix
of the return, including the eight indirect loads. -/
theorem Execution.spaceTrace (e : Execution P t D xs a b z j)
    (r : ForestLoop.Ready t old step 0 xs a) :
    let G := cursor a
    let u := xs.length
    let d := transient G (a.pc+24) m t.n u (D.width xs)
    let L := extra (top G u t.n) d (70+capacity u t.n)
    TabSelect.WordTrace P a (24+j) d ∧
    ∀ k ≤ 24+j, ∀ v ∈ (run P k a).support,
      space v.mem ≤ space a.mem + L ∧ v.peak ≤ max a.peak (space a.mem + L) := by
  obtain ⟨_,le,cap⟩ := writes_extent D t.base xs r.positive
  refine ⟨e.trace,?_⟩
  intro k hk v hv
  have mem := e.trace.storage e.path.writes cap hk hv
  have peak := e.trace.peak e.path.writes cap hk hv
  exact ⟨mem.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _),
    peak.trans (max_le_max_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _))⟩

theorem Execution.price (e : Execution P t D xs a b z j)
    (r : ForestLoop.Ready t old step 0 xs a) :
    z.time ≤ a.time + (xs.length+1)*poly m t.n (D.width xs)
      m.size t.n.size xs.length.size (cursorBits t step) a.pc.size :=
  e.time.trans (Nat.add_le_add_left
    (clock_poly _ _ _ _ _ ((Nat.size_le_size r.upper).trans (last_bits ..))) _)

#print axioms cursorBits
#print axioms poly
#print axioms last_bits
#print axioms completion_poly
#print axioms Initialized.spaceTrace
#print axioms writes_extent
#print axioms Execution.spaceTrace
#print axioms Execution.price
end CVPRelease.AuxFinish
