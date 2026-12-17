import ExactCVP.ReleaseLayerJoinPhysical

/-!
# Reusing the packed output

The next level can index the actual signed cells and path words directly.
Its logical list is Peel.step even when two payloads coincide. No RAM
execution to install a new header or initialize a later ID list is assumed.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image, run → execute

namespace CVPRelease.LayerJoin
open RouteKeysRAM (Table)

variable {W : Window} {a : Table} {p : Buffers} {N B k : ℕ} {xs : List (Fin a.u)}
  {P : Image} {s z : CPU} {m v : Mem}

theorem MiddleSpace.ptr (l : MiddleSpace W a p N) : 201 ∉ middleWrites a p := by
  have ids := l.scan.idHigh
  have home : 257 < p.home := l.scan.homeHigh
  have tmp : 257 < p.temp := l.scan.tmpHigh
  have out : 257 < p.hits := l.scan.outHigh
  rw [middleWrites,Finset.mem_union,not_or]
  refine ⟨?_,l.after_reg (hits_le a) (by decide) (by decide)⟩
  rw [beforeMiddle,Middle.sortWrites,Middle.buildWrites]
  simp only [Finset.mem_union,not_or]
  refine ⟨l.keys.caller (by decide) (by rw [RouteKeysRAM.mem_regs]; decide),?_,?_,?_⟩
  · simp only [Radix.sortWrites,Finset.mem_insert,Radix.mem_writes]
    omega
  · intro hit
    have hw := Slots.footprint_sub hit
    simp only [Slots.mem_writes,Slots.mem_regs,Buffers.scan] at hw
    omega
  · intro hit
    have hw := Middle.footprint_sub hit
    simp only [Middle.mem_writes,Middle.mem_regs,Buffers.scan] at hw
    omega

/-- All caller descriptors, including the ID pointer, have their original
values even partway through the middle pass. The IDs themselves are sorted. -/
theorem MiddlePhysical.pointers (r : MiddlePhysical W P s a p N xs z k)
    (l : MiddleSpace W a p N) (h : Entry a p N xs s.mem)
    (j : ℕ) (hj : j ≤ middleSteps a k) (q : CPU) (hq : q ∈ (execute P j s).support) :
    q.mem 201 = p.ids ∧ q.mem 207 = p.home ∧ Descriptors p N q.mem ∧
      ∀ i, 100 ≤ i → i < 120 → q.mem i = s.mem i := by
  obtain ⟨fr,kept,_,args⟩ := r.saved j hj q hq
  exact ⟨(fr _ l.ptr).trans h.stream.ptr,(kept _ (.inr (.inl rfl))).trans h.stream.table,
    args,fun _ lo hi => kept _ (.inl ⟨lo,hi⟩)⟩

/-- Reinterpretation of the emitted buffers with the old matrix and the
next depth. This definition changes no memory. -/
noncomputable def nextTable (a : Table) (p : Buffers) (N : ℕ) : Table where
  d := a.d
  m := a.m
  j := a.j-1
  u := (hits a).length
  X := EmitPairs.rows a.X (hits a)
  M := a.M
  R := EmitPairs.routes a.R (2*N) (hits a)
  src := p.newX
  mat := a.mat
  paths := p.newR
  tmp := a.tmp
  keys := a.keys
  flags := a.flags

theorem next_order (a : Table) (p : Buffers) (N : ℕ) :
    List.ofFn (rows (nextTable a p N)) = next a N := by
  rw [next_eq,← List.ofFn_get (hits a), List.map_ofFn]
  rfl

/-- The direct load predicates for all three arrays of the next table. -/
structure Resident (a : Table) (v : Mem) : Prop where
  coeff : Edge.TableAt v a.src a.X
  matrix : ∀ (i : Fin (15*a.d)) (k : Fin a.m), v (a.mat+i.val*a.m+k.val) = (a.M i k).val
  paths : Pilot.B.KeysAt v a.paths a.R

theorem MiddleResult.resident (r : MiddleResult a p N m v) :
    Resident (nextTable a p N) v :=
  ⟨r.emitted.coeff,r.input.entry,r.emitted.paths⟩

theorem MiddleResult.widths (r : MiddleResult a p N m v) :
    let b := nextTable a p N
    2*b.u ≤ a.u ∧ b.coeffBits ≤ a.coeffBits ∧ b.pathBits ≤ a.pathBits := by
  intro b
  have count := Middle.twice_hits_le (Middle.byHome a.key) a.side
  exact ⟨count,b.coeffBits_le r.emitted.fit.coeff,b.pathBits_le r.emitted.fit.path⟩

/-- The list view also works for the recursive Peel.go interface. -/
theorem next_list (a : Table) (N : ℕ) :
    Peel.step a.M (Shear.order a.d a.m) (List.ofFn (rows a)).get N a.j = next a N :=
  Peel.view (fun ys => Peel.step a.M (Shear.order a.d a.m) ys N a.j) (rows a)

open CVP.PairStream

/-- Specialization to true packed records identifies the physical arrays
with the next chronological layer of the uncompressed forest. -/
theorem MiddleResult.layer (r : MiddleResult a p N m v)
    (ys : Fin a.u → RouteLayer.Item N a.n) (packed : rows a = RouteLayer.pack ∘ ys)
    (level : a.j = k+1) (depth : ∀ i, (ys i).inner.length = k+1) :
    Stored p ((CVP.PairStream.layer (RouteKey.rowRules a.M (Shear.order a.d a.m))
      (List.ofFn ys)).map RouteLayer.pack) v := by
  rw [← Peel.step_eq a.M (Shear.order a.d a.m) ys depth,← packed,← level]
  exact r.output

theorem RootResult.outputs (r : RootResult a p N B m v)
    (ys : Fin a.u → RouteLayer.Item N a.n) (packed : rows a = RouteLayer.pack ∘ ys)
    (depth : ∀ i, (ys i).inner.length = 0) :
    WordsAt v p.newX (cw ((CVP.PairStream.outputs
      (RouteKey.rowRules a.M (Shear.order a.d a.m)) (List.ofFn ys)).take B)) := by
  rw [← Peel.last_eq a.M (Shear.order a.d a.m) ys depth B,← packed]
  exact r.output

end CVPRelease.LayerJoin
