import ExactCVP.ReleaseRoundArenaSetup

/-!
# One cold cache after the real request table

The table producer's next pointer describes the end of its own stores.
It is not a postcondition on word 212 after the next allocation. Instead
we transport the words of the table and the read-only arrays, then use
the new free port returned by the placed cache text.
-/
namespace CVPRelease.RoundArena

open CVP.Parameters (Schedule cold hot)
open LinftySVP.Algorithm (Program State Memory run WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib (WordsAt PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open RoundImage (Core)
open ColdCache (Input Output finish)
open TrialTable (coldPairs hotPairs copies total)
open GridSwitch (upperBase next)

variable {m n a b f d X L : ℕ} {c : Schedule} {p : Plan}
    {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)}
    {r : Core m n} {P : Program} {s z y : State} {u v : Memory}

theorem after_table (src : ColdCache.Input a b d B t u)
    {T : ℕ} (keep : TurnTable.Preserved d T u v)
    (le : d ≤ f) (ptr : v 212 = (f:ℤ)) (clean : Guest.Clean f v) :
    ColdCache.Input a b f B t v := by
  have ml := src.matrixHigh
  have mh := src.matrixEnd
  have tl := src.targetHigh
  have th := src.targetEnd
  refine ⟨(keep.saved _ (by decide)).trans src.rank,(keep.saved _ (by decide)).trans src.rows,
    (keep.saved _ (by decide)).trans src.scale,(keep.saved _ (by decide)).trans src.matrixPtr,
    (keep.saved _ (by decide)).trans src.targetPtr,ptr,ml,tl,mh.trans le,th.trans le,?_,?_,clean⟩
  · intro i j
    have := Edge.flat_bound i j
    exact (keep.earlier _ (by omega) (by omega)).trans (src.matrix i j)
  · intro i
    exact (keep.earlier _ (by omega) (by omega)).trans (src.target i)

/-- Derive both the cache arguments and the future warm wire at the new
frontier. All high data are transported from Positions.Ready. -/
theorem cache_input (ready : TrialTable.Ready c A t x us z) :
    let f := (z.mem 212).toNat
    let B := (replay A x n).basis
    265 ≤ (z.mem 150).toNat ∧
    ∃ a b k, ColdCache.Input a b f B t z.mem ∧ WireAt k f B t z.mem := by
  intro f B
  obtain ⟨s,entry,_,base,fr,_⟩ := ready.previous
  obtain ⟨g,j,origin,src,_⟩ := ColdCache.entry entry
  have d : (s.mem 212).toNat = ColdCache.frontier c A x j := by
    rw [src.cursor,Int.toNat_natCast]
  have addr : (z.mem 150).toNat = ColdCache.frontier c A x j := by rw [base,d]
  have lo : 265 ≤ (z.mem 150).toNat := addr.symm ▸ src.high
  have le : ColdCache.frontier c A x j ≤ f := by
    rw [← addr, ready.image.out.base, show f = (z.mem 212).toNat from rfl,
      ready.image.out.next, Int.toNat_natCast, Int.toNat_natCast]
    exact Nat.le_add_right ..
  rw [d] at fr
  have keep := TurnTable.preserved ((by decide : 258 ≤ 265).trans src.high) fr
  have ptr : z.mem 212 = (f:ℤ) := by
    unfold f
    rw [ready.image.out.next,Int.toNat_natCast]
  have hdr := origin.header
  have wire : WireAt (CanonGate.start A x g) (ColdCache.frontier c A x j) B t s.mem :=
    ⟨hdr.startHigh,Nat.le_of_add_right_le src.matrixEnd,hdr.fields,src.rank,src.rows,hdr.wire⟩
  exact ⟨lo,_,_,_,after_table src keep le ptr ready.clean,
    wire.keep le (fun _ _ _ => keep.saved _ (by omega))
      (fun _ _ lt => keep.earlier _ (by omega) lt)⟩

private theorem keep_words {ws : List ℤ} (data : WordsAt u d ws)
    (same : ∀ i, 257 ≤ i → i < f → v i = u i) (high : 257 ≤ d) (stop : d+ws.length ≤ f) :
    WordsAt v d ws := by
  intro i
  exact (same _ (by omega) (by omega)).trans (data i)

/-- The cache may use every cell after the descriptors. No equality
between the two frontiers, and no unused gap between them, is required. -/
theorem table_after (img : TrialTable.Image B c X u)
    (out : Output a b (u 212).toNat B t u v) :
    NextTurn.Table v X (coldPairs B c) (upperBase B c X) (hotPairs B c)
      (copies c n) (u 150).toNat (TurnTable.read u) := by
  have old := out.high
  have tab := img.out
  rw [tab.next, Int.toNat_natCast] at old
  have left := img.arrays.high
  have hi := img.arrays.frontier
  obtain ⟨xEnd,yEnd⟩ := TrialTable.layout B c X
  have mid : 257 ≤ upperBase B c X := by omega
  have low : 257 ≤ next B c X := by omega
  have xs := keep_words img.arrays.coldWords old (by omega)
    (by rw [GridRAM.pack_length]; omega)
  have ys := keep_words img.arrays.hotWords old mid (by rw [GridRAM.pack_length]; omega)
  have args := tab.args
  rw [tab.base, Int.toNat_natCast, tab.read_eq]
  refine ⟨⟨(out.low _ (by unfold ColdCache.held; decide)).trans args.coldBase,
    (out.low _ (by unfold ColdCache.held; decide)).trans args.cold,
    (out.low _ (by unfold ColdCache.held; decide)).trans args.hotBase,
    (out.low _ (by unfold ColdCache.held; decide)).trans args.hot,
    (out.low _ (by unfold ColdCache.held; decide)).trans args.copies⟩,
    NextTurn.rows_of_pack xs (fun _ => by omega) (NextTurn.accepted_positive B (cold c n)),
    NextTurn.rows_of_pack ys (fun _ => mid) (NextTurn.accepted_positive B (hot c n)),low,
    (out.low _ (by unfold ColdCache.held; decide)).trans tab.base,?_,
    keep_words tab.table old low (by rw [TurnTable.encoded_length]),fun _ mem => NextTurn.origin mem⟩
  rw [TurnTable.requests_length]
  exact (out.low _ (by unfold ColdCache.held; decide)).trans tab.length

/-- The exact table, live pointer, setup wire, and the global ledger in
one postcondition. The source memory in r remains a separate parameter
so the caller may install its scorer registers before boot. -/
structure Cached (p : Plan) (L : ℕ) (r : Core m n) (z y : State) : Prop
    extends Ledger p L r z.mem where
  high : 265 ≤ (z.mem 150).toNat
  table : r.TableAt y.mem (z.mem 150).toNat r.script
  free : y.mem 212 = (r.floor:ℤ)
  clean : Guest.Clean r.floor y.mem
  wire : ∃ k, WireAt k r.floor r.B r.t y.mem
  live : y.halted = false
  well : WellFormed y

theorem Cached.readback (h : Cached p L r z y) :
    TurnTable.read y.mem = r.script ∧ (y.mem 212).toNat = r.floor ∧
    ((y.mem 212).toNat + r.charge (TurnTable.read y.mem)).size ≤ p.width r.c n L := by
  rw [h.table.read_eq,h.free,Int.toNat_natCast]
  exact ⟨rfl,rfl,h.endpoint_size⟩

theorem Cached.ports (h : Cached p L r z y) :
    ∀ i, i = 150 ∨ i = 151 ∨ i = 212 →
      LinftySVP.Algorithm.bits (y.mem i) ≤ p.width r.c n L := by
  intro i hi
  rcases hi with rfl | rfl | rfl
  · rw [h.table.base,Setup.bits_nat]
    have := h.frontier
    have := h.tableEnd
    exact h.address (by omega)
  · rw [h.table.length,Setup.bits_nat]
    exact h.address (h.count_le.trans (Nat.le_add_right ..))
  · rw [h.free,Setup.bits_nat]
    exact h.address (Nat.le_add_right ..)

/-- Physical certificate of exactly one invocation at the actual table exit. -/
structure CacheRun (P : Program) (z y : State) (a b : ℕ) (B : Basis m n) (t : Fin m → ℚ) :
    Prop where
  site : At P z.pc (ColdCache.program z.pc)
  execution : ColdCache.Execution P z y a b (z.mem 212).toNat (ColdCache.width B t z.mem) B t

theorem CacheRun.library (e : CacheRun P z y a b B t) :
    let f := (z.mem 212).toNat
    let w := ColdCache.width B t z.mem
    let k := ColdCache.ticks m n
    let E := ColdCache.writes f m n
    Runs (ColdCache.window f m n w) ColdCache.text z.mem k E
      (fun v => v = y.mem ∧ Output a b f B t z.mem v) ∧
    PrefixIn ColdCache.text z.mem k E ∧ SameOutside E z.mem y.mem ∧
    run P k z = PMF.pure y ∧ y.pc = z.pc+239 ∧
    FlagImage.Local P z y (ColdCache.cost m n w f.size z.pc.size) ∧
    ∀ j ≤ k, ∀ u ∈ (run P j z).support,
      (u.pc = z.pc+64 ↔ j = ColdCache.packTicks m n+10) ∧ SameOutside E z.mem u.mem := by
  have path := e.execution.exactPath
  exact ⟨path.runs ⟨rfl,e.execution.result⟩,path.writes,path.frame,e.execution.deterministic,e.execution.next,
    e.execution.local_run le_rfl,fun j hj u hu => ⟨e.execution.once e.site hj hu,(e.execution.caller j hj u hu).2⟩⟩

/-- Run the cache immediately after TrialTable.Ready. The high space
required at this point is exactly the floor used in the plan. -/
theorem cache_once (p : Plan) (full : LinearIndependent ℚ A.col)
    (ready : TrialTable.Ready r.c A t x us z)
    (matchTable : Matches r.refs r.c (replay A x n).basis z.mem)
    (basis : r.B = (replay A x n).basis) (target : r.t = t)
    (site : At P z.pc (ColdCache.program z.pc)) :
    let L := (cvpBits A t).length
    let a := p.install L (z.mem 212).toNat r
    ∃ y u v, CacheRun P z y u v r.B r.t ∧ Cached p L a z y := by
  intro L a
  obtain ⟨hi,u,v,k,input,wire⟩ := cache_input ready
  have rank := (Greedy.replay_represents A x full n).independent
  obtain ⟨y,path⟩ := ColdCache.placed input rank ready.live site
  have out := path.result
  have book : Ledger p L a z.mem := from_table p full ready matchTable
  have table := table_after ready.image out
  rw [book.read,← matchTable.xs,← matchTable.ys,← matchTable.right,← matchTable.left,
    ← matchTable.copies] at table
  have le : (z.mem 212).toNat ≤ a.floor := book.frontier
  have saved := wire.keep le (v := y.mem) (fun _ _ _ => out.low _ (by unfold ColdCache.held; omega))
    (fun _ _ lt => out.high _ (by omega) lt)
  refine ⟨y,u,v,by rw [basis,target]; exact ⟨site,path⟩,book,hi,table,out.cursor,out.clean,
    ⟨k,?_⟩,path.live,(path.local_run le_rfl).well ready.well⟩
  change WireAt k a.floor r.B r.t y.mem
  rw [basis,target]
  exact saved

#print axioms ColdCache.text
#print axioms ColdCache.program
#print axioms cache_input
#print axioms table_after
#print axioms CacheRun.library
#print axioms cache_once

end CVPRelease.RoundArena
