import ExactCVP.ReleaseTabAllocateStage

/-! Direct register decoding, public observations and exact prefix costs. -/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

open LinftySVP.Algorithm (Instr instructionCost)

def bases (s : ℕ → ℤ) : Bases :=
  ⟨(s 118).toNat, (s 142).toNat, (s 143).toNat, (s 113).toNat⟩

def scalars (s : ℕ → ℤ) : Scalars := ⟨(s 144).toNat, s 145, s 146, s 147⟩

/-- Conditions on the actual eleven port values. Nonnegative address
words follow from the interval bounds. The numerator is signed. -/
structure Valid (s : ℕ → ℤ) : Prop where
  below : Below (bases s) (s 140).toNat (s 141).toNat (s 117).toNat
  ambient : 0 ≤ s 140
  stride : 0 ≤ s 141
  count : 0 ≤ s 117
  rank : 0 ≤ s 144
  scale : 0 < s 145
  denominator : 0 < s 147

variable {m l u w : ℕ} {D : Bases} {c : Scalars} {s v : Memory}
    {X : IntTable m l} {y : Fin m → ℤ} {xs : List (Coeff l)}
    {A : Basis m l} {t : Fin m → ℚ} {qSq : ℚ}

variable {P : Program} {a z : State} {j : ℕ}

theorem Valid.ports (h : Valid s) :
    Ports (bases s) (scalars s) (s 140).toNat (s 141).toNat (s 117).toNat s := by
  have hu := h.count
  have hm := h.ambient
  have hl := h.stride
  have hn := h.rank
  have hf := h.below.high
  have hr := h.below.rawHigh
  have hx := h.below.matrixHigh
  have hy := h.below.targetHigh
  simp only [bases] at hf hr hx hy
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  all_goals try simp only [bases, scalars]
  all_goals omega

/-- No abstract array, caller-chosen data bound, or correctness of a
precomputed scratch value occurs among the hypotheses. -/
theorem from_words (h : Valid a.mem) (live : a.halted = false)
    (code : At P a.pc (program a.pc)) :
    let D := bases a.mem
    let c := scalars a.mem
    let m := (a.mem 140).toNat
    let l := (a.mem 141).toNat
    let u := (a.mem 117).toNat
    let X := Edge.tableView a.mem D.matrix m l
    let y := Edge.rowView a.mem D.target m
    let xs := AppendRoots.readback l a.mem
    let A := QueryRAM.rational X c.e
    let t := fun i => (y i : ℚ) / c.e
    let qSq := (c.b : ℚ) / c.q
    let zs := select (score A t) (margin c.n₀ qSq) xs
    ∃ z j, Execution P D c X y A t qSq xs a z j ∧
      run P j a = PMF.pure z ∧ z.pc = a.pc+461 ∧ z.halted = false ∧
      z.mem 41 = (zs.length : ℤ) ∧ z.mem 218 = (output D.free u l : ℤ) ∧
      z.mem 113 = a.mem 113 + (capacity u l : ℤ) ∧
      TrimRAM.readRows l z.mem = zs ∧ TableAt z.mem (output D.free u l) zs.get ∧
      DenomRAM.Billed P a z j ∧ z.time ≤ a.time + timeBound D.free a.pc m l u (dataWidth c X y xs) := by
  obtain ⟨z, j, e, rows, free, out, time⟩ :=
    from_memory h.below h.ports h.scale h.denominator live code
  rw [top_eq, Nat.cast_add, ← h.ports.free] at free
  exact ⟨z, j, e, e.path.path, e.returned.1, e.path.live, e.value.count, out, free,
    rows, TrimRAM.table_of_read out rows, e.bill, time⟩

/-- The signed score comparison is inclusive. The physical ID stream
is strictly increasing even in the presence of ties. -/
theorem Result.comparison (r : Result D c X y A t qSq xs v)
    (rep : Represents c X y A t qSq) :
    (TrimRAM.readIDs v).Pairwise (· < ·) ∧
    ∀ i : Fin (distinct xs).length,
      (v (D.free+i.val) : ℚ) = (c.e : ℚ)^2 * score A t ((distinct xs).get i) ∧
      (i.val ∈ TrimRAM.readIDs v ↔
        (v (D.free+i.val) - v 220) * c.q ≤ c.e^2 * ((c.n₀ : ℤ)^3 * c.b)) :=
  ⟨r.result.physical.order, fun i => ⟨r.result.scores rep i, r.result.id_iff i⟩⟩

/-- Whole-list order and exact membership relative to the original
multiset of observations. Each selected row is still physically readable
at the position supplied by the surviving occurrence table. -/
theorem Result.order (r : Result D c X y A t qSq xs v) :
    let zs := TrimRAM.readRows l v
    zs.Nodup ∧ zs.Sublist xs ∧
    (∀ x, x ∈ zs ↔ x ∈ xs ∧ ∀ y ∈ xs, score A t x ≤ score A t y + (c.n₀ : ℚ)^3 * qSq) ∧
    (∀ i j : Fin zs.length, i < j →
      origin D.free xs.length v i.val < origin D.free xs.length v j.val) ∧
    ∀ j : Fin zs.length, ∃ i : Fin xs.length,
      origin D.free xs.length v j.val = (i.val : ℤ) ∧ xs.get i = zs.get j ∧
      (∀ k, xs.get k = xs.get i → k ≤ i) ∧
      ∀ d : Fin l, v (output D.free xs.length l+j.val*l+d.val) = v (D.raw+i.val*l+d.val) := by
  rw [r.read]
  refine ⟨TableRows.select_nodup .., TableRows.select_sublist .., ?_, r.stable, ?_⟩
  · intro x
    rw [TableRows.mem_select_iff, TableRows.margin_eq]
  · intro j
    obtain ⟨i, id, row, last, cells⟩ := r.source j
    exact ⟨i, id, row, last, fun d => (cells d).trans (r.original.rows i d).symm⟩

/-- The deterministic bill is an equality at every prefix, including
time zero relative to the old clock. The inequality bounds every supported
state with the same polynomial, independent of old scratch widths. -/
theorem Execution.all_paths (e : Execution P D c X y A t qSq xs a z j) :
    ∃ (v : ℕ → State) (op : ℕ → Instr),
      (∀ i ≤ j, run P i a = PMF.pure (v i)) ∧ v 0 = a ∧ v j = z ∧
      (∀ i < j, P[(v i).pc]? = some (op i) ∧ run P 1 (v i) = PMF.pure (v (i+1))) ∧
      ∀ i ≤ j, ∀ b ∈ (run P i a).support,
        b = v i ∧ b.halted = false ∧
        b.time = a.time + ∑ f ∈ Finset.range i, instructionCost (v f).mem (op f) ∧
        b.time ≤ a.time + timeBound D.free a.pc m l xs.length (dataWidth c X y xs) ∧
        Preserved D.free xs.length l (distinct xs).length (answer c A t qSq xs).length a.mem b.mem := by
  obtain ⟨v, op, pure, start, stop, step, price⟩ := e.bill
  refine ⟨v, op, pure, start, stop, step, fun i le b mem => ?_⟩
  have same : b = v i := by rwa [pure i le, PMF.mem_support_pure_iff] at mem
  exact ⟨same, MatVec.live_prefix e.path.path e.path.live le mem, by rw [same, price i le],
    (QueryRAM.prefix_word e.path.path e.time le mem 0).1, e.saved _ le _ mem⟩

#print axioms bases
#print axioms scalars
#print axioms Valid.ports
#print axioms from_words
#print axioms Result.comparison
#print axioms Result.order
#print axioms Execution.all_paths

end CVPRelease.TabAllocate
