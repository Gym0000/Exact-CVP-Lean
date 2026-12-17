import ExactCVP.ReleaseGridOrder
import ExactCVP.ReleaseGridRAM
import ExactCVP.ReleaseGridArgs
import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseTurnTableBoundary

/-!
# Chronological grid request materializer

The returning fragment `code pc` has 57 instructions. It writes three
words per request and never dereferences either source pointer.

| Port | Entry | Return |
| --- | --- | --- |
| 131, 132 | cold base X and length c | unchanged |
| 119, 115 | hot base Y and length h | unchanged |
| 125 | copies N | unchanged |
| 212 | frontier f at least 258 | f + 3 T |
| 150, 151 | unrestricted | f, T |

Here T = c + 1 + c h N. Registers 20 through 26 and control cell 256
are scratch. Both loops write forward. The sole fallback is unconditional.
The second loop counts trials, so no pair is visited if N is zero.

* `release` accepts exactly the raw words and the frontier inequality.
  Its one exit memory and exact tick count work at every live placement.
* `trace_stores` identifies every indirect transfer, including its value.
  The charge uses only T and the binary lengths of the six words and PC.
* `placed_arrays` reads real ordered pairs using the returned header. The
  input arrays may alias. `Resident.before` covers data below the frontier.
* `Result.pair_laws` and `Result.laws` give the ordered lists before any
  effects. `Result.grid_order`, `Result.grid_args` and `Result.walk` use the
  accepted sublists of the original grid. `first_ties` states the stable
  choice rule on supported outcomes.
-/

namespace CVPRelease.TurnTable

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open LinftySVP.Algorithm (space)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {X c Y h N f : ℕ} {s : Memory} {P : Program} {x : State}

/-- Direct entry for an enclosing live machine. -/
theorem placed_run (hf : 258 ≤ f) (args : Inputs X c Y h N x.mem) (free : x.mem 212 = (f:ℤ))
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    ∃ z, Placed P x z X c Y h N f ∧ run P (ticks c h N) x = PMF.pure z ∧
      z.pc = x.pc+57 ∧ z.halted = false ∧
      z.time ≤ x.time + timeBudget (count c h N) (inputBits X c Y h N f) x.pc.size ∧
      ∀ fuel, run P (ticks c h N+fuel) x = run P fuel z := by
  obtain ⟨_, path, out⟩ := exact_run hf args free
  obtain ⟨z, _, p⟩ := place path out live here
  exact ⟨z, p, p.law, p.pc, p.live, p.time, p.resume⟩

/-- Same witness for all interpretations. The pair arrays need only avoid
the write footprint. No denominator, distinctness or positivity test is needed. -/
theorem placed_arrays {xs ys : List Grid.Width} (hf : 258 ≤ f)
    (args : Inputs X xs.length Y ys.length N x.mem) (free : x.mem 212 = (f:ℤ))
    (left : Resident x.mem f (count xs.length ys.length N) X xs)
    (right : Resident x.mem f (count xs.length ys.length N) Y ys)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    ∃ z, Placed P x z X xs.length Y ys.length N f ∧
      run P (ticks xs.length ys.length N) x = PMF.pure z ∧
      WordsAt z.mem X (GridRAM.pack xs) ∧ WordsAt z.mem Y (GridRAM.pack ys) ∧
      read z.mem = requests X xs.length Y ys.length N ∧
      (∀ {α : Type} (D : Grid.Width → α) (H : Grid.Width → Grid.Width → α) (a : α),
        decode z.mem D H a = xs.map D ++ a :: xs.flatMap fun i =>
          ys.flatMap fun j => List.replicate N (H i j)) ∧
      ∀ {α : Type} (D : ℚ → PMF α) (H : ℚ → ℚ → PMF α) (a : α),
        actions z.mem D H a = FirstFold.pairPruned D H
          (xs.map GridSolve.decode) (ys.map GridSolve.decode) N a := by
  obtain ⟨z, p, law, _⟩ := placed_run hf args free live here
  have l := left.keep p.path.frame
  have r := right.keep p.path.frame
  exact ⟨z, p, law, l, r, p.out.read_eq, fun D H a => p.out.decode_eq l r D H a,
    fun D H a => p.out.laws l r D H a⟩

/-- Raw ABI, exact log, frame at each prefix, and deterministic charged
execution with any continuation. The destination can contain arbitrary words. -/
theorem release (coldBase : s 131 = (X:ℤ)) (coldCount : s 132 = (c:ℤ))
    (hotBase : s 119 = (Y:ℤ)) (hotCount : s 115 = (h:ℤ)) (copies : s 125 = (N:ℤ))
    (free : s 212 = (f:ℤ)) (hf : 258 ≤ f) :
    let T := count c h N
    let K := ticks c h N
    let W := window X c Y h N f
    let E := writes f T
    let b := inputBits X c Y h N f
    let log := trace X c Y h N f
    K = 24+15*c+20*(c*h*N) ∧ K ≤ 20*(T+1) ∧
    Runs W text s K E (Result X c Y h N f) ∧
    ∃ u, Steps W text s u K ∧ PrefixIn text s K E ∧ SameOutside E s u ∧
      Preserved f T s u ∧ Result X c Y h N f u ∧
      u 150 = (f:ℤ) ∧ u 151 = (T:ℤ) ∧ u 212 = ((f+3*T:ℕ):ℤ) ∧
      WordsAt u f (encode (requests X c Y h N)) ∧ read u = requests X c Y h N ∧
      ((read u).map Request.kind).count 0 = 1 ∧
      log.length = K ∧ log.filterMap id = GridRAM.stores f (encode (requests X c Y h N)) ∧
      ∀ (P : Program) (x : State), x.mem = s → x.halted = false → At P x.pc (code x.pc) →
        ∃ z, z.mem = u ∧ Placed P x z X c Y h N f ∧
          run P K x = PMF.pure z ∧ z.pc = x.pc+57 ∧ z.halted = false ∧
          WritePrefix P x K E ∧ Chunks.Follows P x log ∧ GridRAM.WriteBound P x K (wordBudget b) ∧
          z.time ≤ x.time + timeBudget T b x.pc.size ∧
          z.peak ≤ max x.peak (space s + extraSpace T b) ∧
          (∀ j ≤ K, ∀ v ∈ (run P j x).support, v.halted = false ∧
            SameOutside E s v.mem ∧ Preserved f T s v.mem ∧
            v.time ≤ x.time + timeBudget T b x.pc.size) ∧
          ∀ fuel, run P (K+fuel) x = run P fuel z := by
  intro T K W E b log
  have args : Inputs X c Y h N s := ⟨coldBase,coldCount,hotBase,hotCount,copies⟩
  obtain ⟨u, path, out⟩ := exact_run hf args free
  refine ⟨ticks_eq .., ticks_le .., path.runs out, u, path.steps, path.writes, path.frame,
    preserved hf path.frame, out, out.base, out.length, out.next, out.table, out.read_eq,
    out.one_fallback, trace_length .., trace_stores .., ?_⟩
  rintro P x rfl live here
  obtain ⟨z, mem, p⟩ := place path out live here
  have small := writes_bound hf args free path live here
  exact ⟨z, mem, p, p.law, p.pc, p.live, p.frame, observed hf args free P x rfl live here,
    small, p.time, p.peak hf small, fun _ le _ hv => p.prefix_at hf le hv, p.resume⟩

#print axioms text
#print axioms code
#print axioms trace
#print axioms timeBudget
#print axioms extraSpace
#print axioms read
#print axioms decode
#print axioms runs
#print axioms placed_run
#print axioms placed_arrays
#print axioms Result.grid_order
#print axioms Result.grid_args
#print axioms Result.walk
#print axioms release

end CVPRelease.TurnTable
