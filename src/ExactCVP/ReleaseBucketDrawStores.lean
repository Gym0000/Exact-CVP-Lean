import ExactCVP.ReleaseBucketDrawAccess

/-! # Time and effective destination of every high-memory write -/

namespace CVPRelease.BucketDraw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TapeRAM

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

variable {P : LinftySVP.Algorithm.Program} {s z : LinftySVP.Algorithm.State} {p d f e L : ℕ}
  {E : Finset ℕ}

def WritesCell (P : LinftySVP.Algorithm.Program) (y : LinftySVP.Algorithm.State) (a : ℕ) : Prop :=
  ∃ op, P[y.pc]? = some op ∧ writeTarget y.mem op = some a

/-- At zero-based step f + 8t the unique high target is p + t.
Every other instruction leaves all high words alone. -/
def StorePlan (P : LinftySVP.Algorithm.Program) (s : LinftySVP.Algorithm.State) (d f p L : ℕ) : Prop :=
  ∀ i < d, ∀ y ∈ (run P i s).support, y.halted = false → ∀ a, 256 < a →
    (WritesCell P y a ↔ ∃ t < L, i = f + 8*t ∧ a = p+t)

theorem no_high {i a : ℕ} {y : LinftySVP.Algorithm.State} (wr : WritePrefix P s d E)
    (low : ∀ v ∈ E, v ≤ 256) (hi : i < d) (hy : y ∈ (run P i s).support)
    (live : y.halted = false) (ha : 256 < a) : ¬WritesCell P y a := by
  rintro ⟨op, fetch, hit⟩
  exact Nat.not_le_of_gt ha (low a (wr _ hi _ hy live op fetch a hit))

theorem StorePlan.empty (wr : WritePrefix P s d E) (low : ∀ v ∈ E, v ≤ 256) :
    StorePlan P s d f p 0 := by
  intro i hi y hy live a ha
  simp [no_high wr low hi hy live ha]

theorem StorePlan.pre (wr : WritePrefix P s d E) (low : ∀ v ∈ E, v ≤ 256)
    (next : ∀ y ∈ (run P d s).support, StorePlan P y e f p L) :
    StorePlan P s (d+e) (d+f) p L := by
  intro i hi y hy live a ha
  by_cases early : i < d
  · rw [iff_false_left (no_high wr low early hy live ha)]
    rintro ⟨_, _, eq, _⟩
    omega
  rw [show i = d+(i-d) by omega, LinftySVP.Algorithm.run_add] at hy
  obtain ⟨x, hx, tail⟩ := (PMF.mem_support_bind_iff ..).mp hy
  rw [next x hx (i-d) (by omega) y tail live a ha]
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ => by omega

theorem StorePlan.prepend (path : run P d s = PMF.pure z)
    (wr : WritePrefix P s d E) (low : ∀ v ∈ E, v ≤ 256) (next : StorePlan P z e f p L) :
    StorePlan P s (d+e) (d+f) p L := by
  apply StorePlan.pre wr low
  rw [path]
  intro y hy
  obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
  exact next

theorem StorePlan.append (plan : StorePlan P s d f p L) (fit : ∀ t < L, f+8*t < d)
    (wr : ∀ y ∈ (run P d s).support, WritePrefix P y e E) (low : ∀ v ∈ E, v ≤ 256) :
    StorePlan P s (d+e) f p L := by
  intro i hi y hy live a ha
  by_cases early : i < d
  · exact plan i early y hy live a ha
  rw [show i = d+(i-d) by omega, LinftySVP.Algorithm.run_add] at hy
  obtain ⟨x, hx, tail⟩ := (PMF.mem_support_bind_iff ..).mp hy
  rw [iff_false_left (no_high (wr x hx) low (by omega : i-d < e) tail live ha)]
  rintro ⟨t, ht, eq, _⟩
  have := fit t ht
  omega

theorem StorePlan.cons (first : StorePlan P s 6 1 p 1)
    (law : run P 6 s = PMF.pure z) (rest : StorePlan P z d 3 (p+1) L) :
    StorePlan P s (6+d) 1 p (L+1) := by
  intro i hi y hy live a ha
  by_cases early : i < 6
  · rw [first i early y hy live a ha]
    constructor
    · rintro ⟨t, ht, eq, pt⟩
      exact ⟨t, by omega, eq, pt⟩
    · rintro ⟨t, ht, eq, pt⟩
      exact ⟨t, by omega, eq, pt⟩
  rw [show i = 6+(i-6) by omega, LinftySVP.Algorithm.run_add, law, PMF.pure_bind] at hy
  rw [rest (i-6) (by omega) y hy live a ha]
  constructor
  · rintro ⟨t, ht, eq, pt⟩
    exact ⟨t+1, by omega, by omega, by omega⟩
  · rintro ⟨t, ht, eq, pt⟩
    exact ⟨t-1, by omega, by omega, by omega⟩

open Pilot.B RSA.Machine.Primitives

variable {w : Window}

private theorem store_pair (high : 257 < p) (top : p+(L+1) ≤ w.hi)
    (ready : DrawReady p (L+1) s.mem) (bit : Bool)
    (atOps : At P (drawBit (drawTest s) bit).pc
      (image (block drawStoreOps) (drawBit (drawTest s) bit).pc)) :
    StorePlan P (drawBit (drawTest s) bit) 2 1 p 1 := by
  let x := drawBit (drawTest s) bit
  have safe : safeBlock w drawStoreOps x.mem := (drawStore_ok high top ready bit).safe
  let op : Named.Op (Fin 256) := .add r[23] r[23] r[20]
  have step1 := Steps.atom (w := w) (m := x.mem) op safe.1 safe.2.1
  obtain ⟨z, zm, pc, _, path⟩ := step1 x rfl
  have atOp : At P x.pc (image (.atom op) x.pc) := atOps.first
  have one : run P 1 x = PMF.pure z :=
    (path P rfl atOp _ (drawPlacement_end atOp (by decide))).run
  have ptr : z.mem 22 = (p : ℤ) := by
    rw [zm]
    change ((s.mem.update 23 (if bit then 1 else 0)).update 23 _) 22 = _
    simp [Finsupp.update_apply, ready.ptr]
  have after : P[z.pc]? = some (.store 22 23) := by
    rw [pc]
    exact atOps 1 (by change 1 < 4; decide)
  have start : P[x.pc]? = some (.add 23 23 20) := atOps 0 (by change 0 < 4; decide)
  intro i hi y hy _ a ha
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · obtain rfl : y = x := (PMF.mem_support_pure_iff ..).mp hy
    simp [WritesCell, start, writeTarget]
    omega
  · rw [one] at hy
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
    simp [WritesCell, after, writeTarget, ptr]
    omega

theorem store_round (high : 257 < p) (top : p+(L+1) ≤ w.hi)
    (ready : DrawReady p (L+1) s.mem) (placed : At P s.pc (image drawLoop s.pc))
    (bit : Bool) : StorePlan P (drawBit (drawTest s) bit) 6 1 p 1 := by
  have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered drawBody)) s.pc) := placed
  obtain ⟨_, _, atBody, backAt⟩ := atLoop.whileParts
  let x := drawBit (drawTest s) bit
  have xpc : x.pc = s.pc+3+1 := congrArg (·+1) (drawTest_on ready)
  have atOps : At P x.pc (image (block drawStoreOps) x.pc) := by
    rw [xpc]
    exact atBody.second
  have safe : safeBlock w drawStoreOps x.mem := (drawStore_ok high top ready bit).safe
  let pair : Ops := [.add r[23] r[23] r[20], .store r[22] r[23]]
  let move : Ops := [.add r[22] r[22] r[20], .sub r[21] r[21] r[20]]
  have pairSafe : safeBlock w pair x.mem :=
    ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, trivial⟩
  have pairAt : At P x.pc (image (block pair) x.pc) :=
    fun i hi => atOps i (by change i < 2 at hi; change i < 4; omega) |>.trans
      (by change i < 2 at hi; interval_cases i <;> rfl)
  obtain ⟨z, zm, pc, zl, path⟩ := Steps.block pair pairSafe x rfl
  have first : run P 2 x = PMF.pure z :=
    (path P rfl pairAt _ (drawPlacement_end pairAt (by decide))).run
  have nextAt : At P z.pc (image (block move) z.pc) := by
    rw [pc]
    exact atOps.second.second
  have nextSafe : safeBlock w move z.mem := by
    rw [zm]
    exact safe.2.2.2.2
  have wr : writesIn writerRegs move z.mem := by
    simp [move, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, writerRegs]
  obtain ⟨v, _, vpc, vl, next⟩ := Steps.block move nextSafe z rfl
  have steps := next P (zl rfl) nextAt _ (drawPlacement_end nextAt (by decide))
  have edge : At P v.pc [.const ctl 1, .jmpPos ctl s.pc] := by
    rw [vpc, pc, xpc]
    exact backAt
  have low : WritePrefix P z 4 writerRegs :=
    writePrefix_append steps.run (prefixIn_block move nextSafe wr P z rfl (zl rfl) nextAt)
      (drawTransfer_writes (vl (zl rfl)) edge (by decide))
  refine (store_pair high top ready bit atOps).append (e := 4) (E := writerRegs)
    (by intro t ht; omega) ?_ (by intro a ha; simp [writerRegs] at ha; omega)
  rw [first]
  intro y hy
  obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
  exact low

#print axioms store_round

end CVPRelease.BucketDraw

