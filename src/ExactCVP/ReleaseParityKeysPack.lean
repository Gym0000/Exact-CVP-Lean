import ExactCVP.ReleaseParityKeysBlocks

/-! # A nested execution over all signed coefficient occurrences -/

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

open Edge (Outer controlWrites mem_controlWrites cellWrites)
open ScoreRAM (stores stores_append no_loop_stores loop_stores)

variable {W : Window} {n p out k : ℕ} {s : Mem} {xs : List (Spec.Coeff n)}

/-- The suffix of the destination starting at k is complete. Earlier slots
are unconstrained, including the slot that will be overwritten next. -/
structure Filling (p out : ℕ) (xs : List (Spec.Coeff n)) (k : ℕ) (s : Mem) : Prop where
  input : PackInput p out xs s
  live : Outer s k
  values : ∀ i : Fin xs.length, k ≤ i.val → s (out+i.val) = key (xs.get i)

theorem Filling.control (h : Filling p out xs k s) (lay : PackLayout W p out xs.length n) :
    Filling p out xs k (s.update ctl 1) := by
  have ctrl : ctl ∈ packWrites out xs.length := Finset.mem_union_left _ (by decide)
  refine ⟨h.input.keep lay ((SameOutside.refl _ s).update ctrl 1), ?_, fun i hi => ?_⟩
  · constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl, h.live.one, h.live.count]
  · have ne : out+i.val ≠ ctl := ne_of_gt (lay.slot i).1
    simp [Finsupp.update_apply, ne, h.values i hi]

/-- A row has only one possible high write, at the original occurrence ID. -/
theorem body_exact (i : Fin xs.length) (lay : PackLayout W p out xs.length n)
    (h : Filling p out xs (i.val+1) s) (fit : FitsTable (W.env 0).width xs.get)
    (wide : n ≤ (W.env 0).width) :
    ∃ v, Traced W packBody s v (bodyTicks n) (cellWrites (out+i.val)) (bodyLog p out xs i) ∧
      Outer v i.val ∧ v (out+i.val) = key (xs.get i) := by
  obtain ⟨a, first, live, ptr⟩ := address_exact i lay h.live h.input.dim h.input.base
  have src := h.input.keep lay (first.frame.mono Finset.subset_union_left)
  obtain ⟨b, read, acc⟩ := row_exact (lay.row i) src.dim ptr (src.coeff i) (fit i) wide
  have dest := (read.frame 211 (by decide)).trans src.dest
  obtain ⟨v, put, done⟩ := store_exact i lay.dest (live.keep read.frame) dest acc
    ((key_bits _).trans wide)
  have sub : controlWrites ⊆ cellWrites (out+i.val) := Finset.subset_insert ..
  exact ⟨v, (first.enlarge sub).seq ((read.enlarge (Edge.edge_subset.trans sub)).seq put), done⟩

theorem pack_step (i : Fin xs.length) (lay : PackLayout W p out xs.length n)
    (h : Filling p out xs (i.val+1) s) (fit : FitsTable (W.env 0).width xs.get)
    (wide : n ≤ (W.env 0).width) :
    ∃ v, Traced W packBody s v (bodyTicks n) (packWrites out xs.length) (bodyLog p out xs i) ∧
      Filling p out xs i.val v := by
  obtain ⟨v, path, live, here⟩ := body_exact i lay h fit wide
  have full := path.enlarge (cell_sub out i)
  refine ⟨v, full, h.input.keep lay full.frame, live, fun j hj => ?_⟩
  by_cases eq : j = i
  · exact eq.symm ▸ here
  have ne : j.val ≠ i.val := fun e => eq (Fin.ext e)
  have high := (lay.slot j).1
  have free : out+j.val ∉ cellWrites (out+i.val) := by
    rw [cellWrites, Finset.mem_insert, mem_controlWrites]
    omega
  exact (path.frame _ free).trans (h.values j (by omega))

structure Packed (p out : ℕ) (xs : List (Spec.Coeff n)) (v : Mem) : Prop where
  input : PackInput p out xs v
  values : ∀ i : Fin xs.length, v (out+i.val) = key (xs.get i)
  control : v ctl = 1

theorem Packed.offsets (h : Packed p out xs s) (i : Fin xs.length) :
    s (out+i.val) = (keys xs i : ℤ) := (h.values i).trans (keys_cast xs i).symm

/-- Exact ticks and every physical indirect access, for arbitrary placement.
When u is zero the outer test exits before reading any coefficient. -/
theorem pack_exact (lay : PackLayout W p out xs.length n) (h : PackInput p out xs s)
    (fit : FitsTable (W.env 0).width xs.get) (wide : n ≤ (W.env 0).width) :
    ∃ v, Traced W packText s v (packTicks xs.length n) (packWrites out xs.length)
      (packLog p out xs) ∧ Packed p out xs v := by
  obtain ⟨a, init, live⟩ := init_exact lay.dest h.rows
  have first := init.enlarge (show controlWrites ⊆ packWrites out xs.length from
    Finset.subset_union_left)
  have start : Filling p out xs xs.length a :=
    ⟨h.keep lay first.frame, live, fun i hi => (Nat.not_le.mpr i.isLt hi).elim⟩
  have ctrl : ctl ∈ packWrites out xs.length := Finset.mem_union_left _ (by decide)
  obtain ⟨v, path, done, control⟩ := Traced.countdown (reg := r[26]) (b := packBody)
    (I := Filling p out xs) (f := bodyLog p out xs) lay.dest.room ctrl lay.dest.count
    (bodyLog_length p out xs) (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control lay)
    (fun i _ inv => pack_step i lay inv fit wide) start
  exact ⟨v, first.seq path, done.input, fun i => done.values i (Nat.zero_le _), control⟩

theorem pack_run (lay : PackLayout W p out xs.length n) (h : PackInput p out xs s)
    (fit : FitsTable (W.env 0).width xs.get) (wide : n ≤ (W.env 0).width) :
    Runs W packText s (packTicks xs.length n) (packWrites out xs.length) (Packed p out xs) := by
  obtain ⟨_, path, done⟩ := pack_exact lay h fit wide
  exact path.runs done

theorem body_store (p out : ℕ) (xs : List (Spec.Coeff n)) (i : Fin xs.length) :
    stores (bodyLog p out xs i) = [(out+i.val, key (xs.get i))] := by
  rw [bodyLog, stores_append, stores_append, rowLog, stores_append, no_loop_stores]
  · rfl
  · intro j
    rfl

/-- The sequence of high stores is exactly the reverse of the ID order.
Equal rows still have their own distinct slots. -/
theorem pack_order (p out : ℕ) (xs : List (Spec.Coeff n)) :
    stores (packLog p out xs) =
      List.ofFn (fun i : Fin xs.length => (out+i.rev.val, key (xs.get i.rev))) := by
  rw [packLog, stores_append, loop_stores
    (fun i : Fin xs.length => (out+i.val, key (xs.get i))) (body_store p out xs)]
  rfl

theorem pack_contract (lay : PackLayout W p out xs.length n) (h : PackInput p out xs s)
    (fit : FitsTable (W.env 0).width xs.get) (wide : n ≤ (W.env 0).width) :
    Runs W packText s (packTicks xs.length n) (packWrites out xs.length) (fun v =>
      Packed p out xs v ∧ SameOutside (packWrites out xs.length) s v ∧
      ∀ i : Fin xs.length, v (out+i.val) = (keys xs i : ℤ)) ∧
    PrefixIn packText s (packTicks xs.length n) (packWrites out xs.length) ∧
    Observed packText s (packLog p out xs) ∧
    stores (packLog p out xs) =
      List.ofFn (fun i : Fin xs.length => (out+i.rev.val, key (xs.get i.rev))) := by
  obtain ⟨_, path, done⟩ := pack_exact lay h fit wide
  exact ⟨path.runs ⟨done, path.frame, done.offsets⟩, path.writes, path.accesses, pack_order ..⟩

#print axioms Filling.control
#print axioms pack_step
#print axioms Packed.offsets
#print axioms body_store
#print axioms body_exact
#print axioms pack_exact
#print axioms pack_run
#print axioms pack_order
#print axioms pack_contract

end CVPRelease.ParityKeys
