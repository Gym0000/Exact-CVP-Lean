import ExactCVP.ReleaseRouteEvent
import ExactCVP.ReleaseRootPass
import ExactCVP.ReleaseRouteKeysRAMClients

/-!
# Materializing one level of grouping keys and raw sides

The fixed coin-free `text` has 195 instructions. Its entry header at
100 through 109 is d, m, remaining depth j, row count u, signed coefficient
base, binary matrix base, path base, temporary vector base, key base and
side base. Rows have stride n = 15*d+m. Matrix entries are individual
0/1 words in row-major order. The entire bank 100 through 119 is protected.

`Layout` uses six high half-open intervals. The three input lengths are
u*n, 15*d*m and u. The three writable lengths are n, u and u. Only the
writable intervals need separation from every other interval. All bases
are above 256. The bound `Table.width` is for the proof and is never
loaded from RAM. No initial value is required in any temporary or output.

The setup computes w = 1+(j+2)/3, b = (w+1)*n and the shift multiplier
by b doublings. The loop runs through IDs in descending order. Each visit
runs the unchanged `KeyRow.text` and the one-row `PackRows.packRows`.
The packer uses the final key slot as a temporary. An indirect load of
the path supplies both the high label and the raw side bit. The finish
loop measures the largest path by successive divisions by two.

The key pointer, row count, one, radix width and side pointer return in
200, 202, 203, 206 and 208. The entries of 201, 204, 207, 209 and 221
survive. `slots_run`, `middle_run` and `root_run` give direct continuations
when the caller also supplies the respective ID array and descriptors.

## Main theorems

* `physical` packages arbitrary placement, exact clock and step charges,
  prefix bounds, the frame, both columns and the breakpoints of every row.
* `table_exact`, `table_run` and `table_words` are the memory interfaces.
  `Table.row_formula` and `Table.clock_formula` give closed counts.
  `Placed.bound` gives time linear in u+1 times an explicit polynomial in
  n, j, input widths and the address bit length.
* `Table.key_width` uses `RouteWord.merge_bits`. `Result.root` uses
  unsheared parity, including for negative coefficients. For paths from
  records, `Result.middle_group` and `Result.root_group` identify the
  grouping equivalence and the side with those of the release events.

## Check order

Use the ReleaseRouteKeysRAM stem with suffixes Clock, Dot, Digit, Scan,
Key, Spec, Memory, Code, Setup, Calls, Path, Emit, Loop, Size, Run, Cost,
Placed, Visits, Join, Events, Fixture, Tests, Clients, then this entry.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

variable {a : Table} {W : Window} {s z : CPU} {P : Image} {m v : Mem}

/-- The two requested arrays in the library's flat buffer representation. -/
def Columns (a : Table) (v : Mem) : Prop :=
  WordsAt v a.keys (List.ofFn fun i =>
    (RouteWord.merge (RouteKey.residueBits a.j) (a.R i)
      (RouteKey.vectorKey a.M (Shear.order a.d a.m) a.j (a.X i)) : ℤ)) ∧
  WordsAt v a.flags (List.ofFn fun i => ((RouteWord.side (a.R i)).toNat : ℤ))

theorem Result.columns (r : Result a v) : Columns a v := by
  constructor
  · intro i
    simpa only [List.get_eq_getElem,List.getElem_ofFn,Table.key,Table.vector,Table.w] using
      r.keysAt ⟨i.val,by simpa using i.isLt⟩
  · intro i
    simpa only [List.get_eq_getElem,List.getElem_ofFn,Table.side] using
      r.flagsAt ⟨i.val,by simpa using i.isLt⟩

theorem table_words (l : Layout a W) (h : Input a m) :
    Runs W text m a.clock (writes a) (fun v => Columns a v ∧ Result a v ∧ Preserved a m v) :=
  (table_run l h).result fun _ fr r => ⟨r.columns,r,preserved l h fr⟩

/-- The composable execution is pinned to the actual caller's return memory. -/
theorem Placed.runs (r : Placed W P s a z) (l : Layout a W) (h : Input a s.mem)
    (live : s.halted = false) (placed : At P s.pc (code s.pc)) :
    Runs W text s.mem a.clock (writes a) (fun v => v = z.mem ∧ Result a v) := by
  obtain ⟨v,path,_,_,_⟩ := table_exact l h
  obtain ⟨t,mem,_,_,all⟩ := path s rfl
  have eq : z = t := (PMF.mem_support_pure_iff _ _).mp (by
    rw [← (all P live placed _ le_rfl).run,r.returned.span.run]
    simp)
  have same : z.mem = v := eq ▸ mem
  rw [← same] at path
  exact ⟨z.mem,a.clock,path,le_rfl,⟨rfl,r.returned.value⟩,r.returned.frame,r.returned.prefixIn⟩

/-- Use any uniform coefficient and path widths, even if the caller reserves
a larger window. The only dependence on the data and code addresses is A. -/
theorem Placed.bound (r : Placed W P s a z) {x l : ℕ} (hx : Edge.FitsTable x a.X)
    (hr : ∀ i, (a.R i).size ≤ l) :
    let A := addrBits (max W.hi (s.pc+195))
    z.time ≤ s.time + (a.u+1) * (unitBound a.n a.j x l A * levelBound a.n a.j l) := by
  intro A
  have coeff := a.coeffBits_le hx
  have path := a.pathBits_le hr
  have unit : unitBound a.n a.j a.coeffBits a.pathBits A ≤ unitBound a.n a.j x l A := by
    unfold unitBound payload
    apply Nat.add_le_add_left
    exact Nat.pow_le_pow_left (by omega) _
  have level : levelBound a.n a.j a.pathBits ≤ levelBound a.n a.j l := by
    unfold levelBound
    omega
  exact r.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul unit level)) _)

structure Physical (W : Window) (P : Image) (s : CPU) (a : Table) (z : CPU) : Prop
    extends Placed W P s a z where
  sameRun : Runs W text s.mem a.clock (writes a) (fun v => v = z.mem ∧ Result a v)
  columns : Columns a z.mem
  kept : Preserved a s.mem z.mem
  visits : ∀ i : Fin a.u, ∃ x y, Visit W P s a i x y

/-- Complete level execution. The row and level clocks refer to the same
placed instructions. No positivity, route encoding or initialized scratch
hypothesis is needed, including at depth zero and for empty levels. -/
theorem physical (l : Layout a W) (h : Input a s.mem) (live : s.halted = false)
    (placed : At P s.pc (code s.pc)) : ∃ z, Physical W P s a z := by
  obtain ⟨z,r,visits⟩ := table_visits l h live placed
  exact ⟨z,r,r.runs l h live placed,r.returned.value.columns,preserved l h r.returned.frame,visits⟩

#print axioms setup
#print axioms residues
#print axioms pack
#print axioms merge
#print axioms finish
#print axioms text
#print axioms code
#print axioms row
#print axioms loop
#print axioms withSlots
#print axioms withMiddle
#print axioms withRoot
#print axioms Clock.keyTicks
#print axioms rowTicks
#print axioms ticks
#print axioms Table.clock
#print axioms Table.width
#print axioms entryTick
#print axioms rowCharge
#print axioms charge
#print axioms clean
#print axioms Clock.key_exact
#print axioms Table.key_width
#print axioms Table.route_width
#print axioms Table.row_formula
#print axioms Table.clock_formula
#print axioms Result.root
#print axioms Result.raw
#print axioms Result.middle_group
#print axioms Result.root_group
#print axioms row_exact
#print axioms row_run
#print axioms row_placed
#print axioms loop_exact
#print axioms loop_run
#print axioms table_exact
#print axioms table_run
#print axioms table_words
#print axioms table_placed
#print axioms table_visits
#print axioms paid_of_run
#print axioms Placed.execution
#print axioms Placed.bound
#print axioms physical
#print axioms slots_run
#print axioms middle_run
#print axioms root_run
#print axioms Tests.root
#print axioms Tests.first
#print axioms Tests.fullTurn
#print axioms Tests.wrapped
#print axioms Tests.noRows
#print axioms Tests.zeroDim
#print axioms Tests.zeroColumns
#print axioms Tests.largeExponent
#print axioms Tests.dirty
#print axioms Tests.caller
#print axioms Tests.placed
#print axioms Tests.toMiddle
#print axioms Tests.toRoot

end CVPRelease.RouteKeysRAM
