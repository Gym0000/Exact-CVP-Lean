import ExactCVP.ReleasePeelRAMLoop

/-! # Reading the ordered answers from the final memory -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

open CVP.IntegerAveraging

/-- The two equalities allow for the dependent change in dimension between
the iterated source and the original one. Neither flattening nor equality of
flat arrays by itself would determine a count in dimension zero. -/
theorem answer_bottom (a : Source) (B : ℕ) :
    cw (answer a B) = cw (LayerJoin.last (bottom a).table B) ∧
    (answer a B).length = LayerInit.count (bottom a) B := by
  induction j : a.j generalizing a with
  | zero =>
    rw [bottom_zero j]
    exact ⟨congrArg cw (answer_zero j B),answer_length j B⟩
  | succ i ih =>
    rw [bottom_step j,answer_step j]
    exact ih (nextSource a) (by rw [next_level,j,Nat.add_sub_cancel])

theorem answer_le (a : Source) (B : ℕ) : (answer a B).length ≤ B :=
  (answer_bottom a B).2.trans_le (LayerJoin.topHits_le ..)

theorem words_iff {n : ℕ} (xs : List (Vec n)) (m : Mem) (p : ℕ) :
    WordsAt m p (cw xs) ↔ Edge.TableAt m p xs.get := by
  rw [Edge.tableAt_iff_words,EmitPairs.table_words,List.ofFn_get]

/-- Both output arrays have their published physical bases. The word
count in 212 counts vectors, even if a row occupies zero cells. -/
structure Output (a : Source) (B : ℕ) (v : Mem) : Prop where
  header : Entry (bottom a) B v
  base : v 110 = (dest a B : ℤ)
  pathBase : v 111 = (routes a B : ℤ)
  free : v 115 = (firstFree a B : ℤ)
  count : v 212 = ((answer a B).length : ℤ)
  left : v 204 = ((B-(answer a B).length : ℕ) : ℤ)
  debit : v 212 = v 116 - v 204
  words : WordsAt v (dest a B) (cw (answer a B))
  paths : WordsAt v (routes a B) ((LayerJoin.topHits (bottom a).table B).map fun h =>
    (EmitPairs.route (bottom a).R (2*(bottom a).N) h : ℤ))
  cursor : v 205 = (((((bottom a).top B).hits + 3*(answer a B).length) : ℕ) : ℤ)
  stopped : v 202 = ((bottom a).u : ℤ) ∨ v 204 = 0

variable {a : Source} {B k : ℕ} {P : Image} {s w z : CPU} {v : Mem}

theorem output (h : Valid (bottom a)) (e : Entry (bottom a) B s.mem) (quota : s.mem 204 = (B : ℤ))
    (call : LayerInit.RootLinked P s (bottom a) B w z k) : Output a B z.mem := by
  have init := call.initial.returned.value
  have out := call.returned.value
  have keep := LayerInit.keep_both h
    init.space.free call.returned.frame
  have header := e.keep keep
  obtain ⟨words,len⟩ := answer_bottom a B
  refine ⟨header,out.args.outX,out.args.outR,(out.kept 115 (.inl (by decide))).trans init.endPtr,
    ?_,?_,?_,?_,out.routes,?_,out.stopped⟩
  · rw [len]; exact out.emitted.input.args.count
  · rw [len]; exact out.remaining
  · rw [header.total,← quota,← init.saved]
    exact out.debit
  · rw [words]; exact out.output
  · rw [len]; exact out.cursor

theorem Output.total (o : Output a B v) : v 116 = (B : ℤ) := o.header.total

theorem Output.level (o : Output a B v) : v 102 = 0 := by
  rw [o.header.input.level,bottom_level,Int.natCast_zero]

theorem Output.read (o : Output a B v) (i : Fin (answer a B).length) (j : Fin a.n) :
    v (dest a B + i.val*a.n + j.val) = (answer a B).get i j :=
  (words_iff _ _ _).mp o.words i j

theorem Output.layout (o : Output a B v) :
    v 111 = v 110 + (B : ℤ)*a.n ∧ v 115 = v 111 + (B : ℤ) := by
  have endX : routes a B = dest a B + B*(bottom a).n := rfl
  have endR : firstFree a B = routes a B+B := rfl
  rw [o.base,o.free,o.pathBase,endR,endX,bottom_dim]
  simp

theorem Output.online (o : Output a B v) (xs : List (RouteLayer.Item a.N a.n))
    (packed : rows a = xs.map RouteLayer.pack)
    (depth : ∀ x ∈ xs, x.inner.length = a.j) :
    let ys := (CVP.PairStream.outputs (RouteKey.rowRules a.M (Shear.order a.d a.m)) xs).take B
    v 212 = (ys.length : ℤ) ∧ v 204 = ((B-ys.length : ℕ) : ℤ) ∧
    WordsAt v (dest a B) (cw ys) ∧ Edge.TableAt v (dest a B) ys.get := by
  dsimp only
  rw [← chronological B xs packed depth]
  exact ⟨o.count,o.left,o.words,(words_iff ..).mp o.words⟩

#print axioms answer_bottom
#print axioms output
#print axioms Output.read
#print axioms Output.online

end CVPRelease.PeelRAM
