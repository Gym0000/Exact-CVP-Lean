import ExactCVP.ReleaseSpineRAMQuiet

/-! # Six charged stores to arbitrary, possibly dirty high memory -/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
variable {d j l : ℕ} {u : Memory} {W : Window}

open LinftySVP.Algorithm.Structured.Op (instruction)

def emitWrites (d l : ℕ) := ({217,220} : Finset ℕ) ∪ rg d l

def saveWrites (d : ℕ) := insert 218 (emitWrites d 6)

theorem mem_emit {r : ℕ} :
    r ∈ emitWrites d l ↔ (r = 217 ∨ r = 220) ∨ d ≤ r ∧ r < d+l := by
  simp only [emitWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]

theorem mem_save {r : ℕ} :
    r ∈ saveWrites d ↔ r = 218 ∨ (r = 217 ∨ r = 220) ∨ d ≤ r ∧ r < d+6 := by
  simp only [saveWrites, Finset.mem_insert, mem_emit]

theorem save_sub (d : ℕ) : saveWrites d ⊆ writes d 1 := by
  intro r h
  rw [mem_save] at h
  rw [mem_writes, mem_bank, top]
  rcases h with rfl | (rfl | rfl) | h
  all_goals first | exact .inr h | exact .inl (.inr (.inr (by decide)))

def Usable (r : Fin 256) : Prop := r.val < 217 ∧ r.val ≠ 56 ∧ r.val ≠ 57

theorem push_trace (r : Fin 256) (ok : Usable r) (low : 257 ≤ d) (hi : d < W.hi)
    (ptr : u 217 = (d : ℤ)) (one : u 219 = 1)
    (width : bits (u r.val) ≤ (W.env 0).width) :
    ∃ v, Trace W (emitWrites d 1) (push r) u v 3 ∧ Quiet (push r) u 3 ∧
      v d = u r.val ∧ v 217 = ((d+1 : ℕ) : ℤ) := by
  obtain ⟨lt, ne, ne'⟩ := ok
  have room : ctl < W.hi := by change 256 < _; omega
  have st := Build.store_run (E := emitWrites d 1) (m := u) r[217] r d room
    (by simp [mem_emit]) ptr hi width
  let x := u.update d (u r.val)
  have read : x r.val = u r.val := by simp [x, Finsupp.update_apply, show r.val ≠ d by omega]
  have w : bits (x r.val) ≤ (W.env 0).width := by rwa [read]
  have use := Build.add_run (E := emitWrites d 1) (m := x) r[220] r r room
    (by simp [mem_emit]) w w
  let y := x.update 220 (x r.val + x r.val)
  have py : y 217 = (d : ℤ) := by
    simp [y, x, Finsupp.update_apply, show 217 ≠ d by omega, ptr]
  have oy : y 219 = 1 := by
    simp [y, x, Finsupp.update_apply, show 219 ≠ d by omega, one]
  have inc := Build.add_run (E := emitWrites d 1) (m := y) r[217] r[217] r[219] room
    (by simp [mem_emit])
    (by change bits (y 217) ≤ _; rw [py]; exact address_word hi.le)
    (by change bits (y 219) ≤ _; rw [oy]; exact WarmTargets.one_width W)
  refine ⟨_, st.seq (use.seq inc), ?_, ?_, ?_⟩
  · refine Quiet.seq (Quiet.atom _ ?_) st.steps (Quiet.seq (Quiet.atom _ ?_) use.steps
      (Quiet.atom (.add r[217] r[217] r[219]) ?_))
    · intro q hq
      simp [Named.Op.lower, instruction, memoryAddresses, ptr]
      omega
    all_goals
      intro q hq
      simp [Named.Op.lower, instruction, memoryAddresses]
      omega
  · change (y.update 217 (y 217 + y 219)) d = _
    simp [y, x, Finsupp.update_apply, show d ≠ 217 by omega, show d ≠ 220 by omega]
  · change (y.update 217 (y 217 + y 219)) 217 = _
    simp [py, oy]

theorem emit_trace (rs : List (Fin 256)) (ok : ∀ r ∈ rs, Usable r)
    (low : 257 ≤ d) (hi : d+rs.length ≤ W.hi) (ptr : u 217 = (d : ℤ))
    (one : u 219 = 1) (width : ∀ r ∈ rs, bits (u r.val) ≤ (W.env 0).width) :
    ∃ v, Trace W (emitWrites d rs.length) (emit rs) u v (3*rs.length) ∧
      Quiet (emit rs) u (3*rs.length) ∧
      WordsAt v d (rs.map fun r => u r.val) ∧ v 217 = ((d+rs.length : ℕ) : ℤ) := by
  induction rs generalizing d u with
  | nil => exact ⟨u, Trace.skip .., Quiet.skip _, wordsAt_nil u d, ptr⟩
  | cons r rs ih =>
    rw [List.length_cons] at hi ⊢
    obtain ⟨x, head, first, hd, inc⟩ := push_trace r (ok _ List.mem_cons_self) low
      (by omega : d < W.hi) ptr one (width _ List.mem_cons_self)
    have good (a) (ha : a ∈ rs) := ok a (List.mem_cons_of_mem r ha)
    have keep (a : Fin 256) (ha : a ∈ rs) : x a.val = u a.val := by
      have := (good a ha).1
      apply head.frame
      rw [mem_emit]
      omega
    have still : x 219 = 1 :=
      (head.frame 219 (by rw [mem_emit]; omega)).trans one
    obtain ⟨v, tail, safe, words, stop⟩ :=
      ih good (by omega : 257 ≤ d+1) (by omega) inc still
        (fun a ha => by rw [keep a ha]; exact width a (List.mem_cons_of_mem _ ha))
    have sub₁ : emitWrites d 1 ⊆ emitWrites d (rs.length+1) := by
      intro i h; rw [mem_emit] at h ⊢; omega
    have sub₂ : emitWrites (d+1) rs.length ⊆ emitWrites d (rs.length+1) := by
      intro i h; rw [mem_emit] at h ⊢; omega
    rw [show 3*(rs.length+1) = 3+3*rs.length by omega, emit, List.map_cons]
    refine ⟨v, (head.mono sub₁).seq (tail.mono sub₂), first.seq head.steps safe,
      wordsAt_cons.mpr ⟨(tail.frame d (by rw [mem_emit]; omega)).trans hd, ?_⟩, ?_⟩
    · have eq : rs.map (fun a => x a.val) = rs.map (fun a => u a.val) :=
        List.map_congr_left keep
      rwa [eq] at words
    · rwa [show d+(rs.length+1) = d+1+rs.length by omega]

/-- The list is a specification of the six sources in the compiled writer. -/
def snapshot (u : Memory) : List ℤ := [u 211, u 212, u 213, u 50, u 51, u 55]

theorem save_trace (low : 257 ≤ d) (hi : d+6 ≤ W.hi) (small : j ≤ W.hi)
    (ptr : u 217 = (d : ℤ)) (count : u 218 = (j : ℤ)) (one : u 219 = 1)
    (width : ∀ r ∈ sources, bits (u r.val) ≤ (W.env 0).width) :
    ∃ v, Trace W (saveWrites d) save u v 19 ∧ Quiet save u 19 ∧
      WordsAt v d (snapshot u) ∧ v 217 = ((d+6 : ℕ) : ℤ) ∧ v 218 = ((j+1 : ℕ) : ℤ) := by
  have ok : ∀ r ∈ sources, Usable r := by
    simp [sources, Usable]
  obtain ⟨x, tr, safe, row, cursor⟩ := emit_trace sources ok low hi ptr one width
  have keep (i : ℕ) (hi : i = 218 ∨ i = 219) : x i = u i :=
    tr.frame i (by rw [mem_emit]; omega)
  have cx := (keep 218 (.inl rfl)).trans count
  have ox := (keep 219 (.inr rfl)).trans one
  have inc := Build.add_run (E := saveWrites d) (m := x) r[218] r[218] r[219]
    (by change 256 < W.hi; omega) (by simp [mem_save])
    (by change bits (x 218) ≤ _; rw [cx]; exact address_word small)
    (by change bits (x 219) ≤ _; rw [ox]; exact WarmTargets.one_width W)
  have sub : emitWrites d sources.length ⊆ saveWrites d := Finset.subset_insert _ _
  refine ⟨_, (tr.mono sub).seq inc, safe.seq tr.steps
    (Quiet.atom (.add r[218] r[218] r[219]) ?_), ?_, ?_, ?_⟩
  · intro q hq
    simp [Named.Op.lower, instruction, memoryAddresses]
    omega
  · intro i
    change (x.update 218 (x 218+x 219)) (d+i.val) = _
    rw [Finsupp.update_apply, ite_eq_right (by omega)]
    exact row i
  · change (x.update 218 (x 218+x 219)) 217 = _
    rw [Finsupp.update_apply, ite_eq_right (by decide)]
    exact cursor
  · change (x.update 218 (x 218+x 219)) 218 = _
    simp [cx, ox]

#print axioms emit_trace
#print axioms save_trace

end CVPRelease.SpineRAM
