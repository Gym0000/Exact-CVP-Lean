import ExactCVP.ReleasePeelRAMVisits

/-! # Packed paths, online order and physical coefficient lookup -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

open CVP.PairStream

variable {a : Source} {i B f k : ℕ} {v : Mem} {W : Window} {P : Image} {s z u : CPU}

theorem descend_groups (a : Source) (i : ℕ) : (descend a i).N = a.N := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih => exact ih (nextSource a)

/-- Follow trigger identifiers back to a single original occurrence.
The other two identifiers of a hit supply its signed midpoint. -/
theorem origin (a : Source) (i : ℕ) (l : Fin (descend a i).u) :
    ∃ j : Fin a.u, (descend a i).R l = (RouteWord.next a.N)^[i] (a.R j) := by
  induction i generalizing a with
  | zero => exact ⟨l,rfl⟩
  | succ i ih =>
    obtain ⟨j,eq⟩ := ih (nextSource a) l
    refine ⟨((LayerJoin.hits a.table).get j).1,?_⟩
    rw [Function.iterate_succ_apply]
    exact eq

theorem packed_origin (xs : List (RouteLayer.Item a.N a.n))
    (packed : rows a = xs.map RouteLayer.pack) (i : ℕ) (l : Fin (descend a i).u) :
    ∃ x ∈ xs, (descend a i).R l = (RouteWord.next a.N)^[i] (RouteWord.route x) := by
  obtain ⟨j,eq⟩ := origin a i l
  have h : (a.R j,a.X j) ∈ rows a := List.mem_ofFn.mpr ⟨j,rfl⟩
  rw [packed] at h
  obtain ⟨x,mem,hx⟩ := List.mem_map.mp h
  have p : RouteWord.route x = a.R j := congrArg Prod.fst hx
  exact ⟨x,mem,by rw [p]; exact eq⟩

/-- At the actual guard after i iterations a path is an ordered suffix
of the original inner digits followed by the final digit. -/
theorem Guard.suffix_word (g : Guard W P a B s z k i u f)
    (xs : List (RouteLayer.Item a.N a.n)) (packed : rows a = xs.map RouteLayer.pack)
    (l : Fin (descend a i).u) :
    ∃ x ∈ xs, u.mem ((descend a i).paths+l.val) =
      (RouteWord.code ((x.inner ++ [x.rootDigit]).drop i) : ℤ) := by
  obtain ⟨x,mem,eq⟩ := packed_origin xs packed i l
  refine ⟨x,mem,(g.entry.input.resident.paths l).trans ?_⟩
  change ((descend a i).R l : ℤ) = _
  rw [eq,RouteWord.route,RouteSuffix.drop_code]

theorem root_digit (xs : List (RouteLayer.Item a.N a.n)) (packed : rows a = xs.map RouteLayer.pack)
    (depth : ∀ x ∈ xs, x.inner.length = a.j) (l : Fin (bottom a).u) :
    ∃ x ∈ xs, (bottom a).R l = RouteWord.code [x.rootDigit] := by
  obtain ⟨x,mem,eq⟩ := packed_origin xs packed a.j l
  exact ⟨x,mem,eq.trans (by rw [← depth x mem]; exact RouteSuffix.route_root x)⟩

theorem root_digit_lt (xs : List (RouteLayer.Item a.N a.n))
    (packed : rows a = xs.map RouteLayer.pack) (depth : ∀ x ∈ xs, x.inner.length = a.j)
    (l : Fin (bottom a).u) : (bottom a).R l < 2*(bottom a).N := by
  obtain ⟨x,_,eq⟩ := root_digit xs packed depth l
  rw [eq,show (bottom a).N = a.N from descend_groups a a.j]
  simpa only [List.length_singleton,pow_one] using RouteWord.small [x.rootDigit]

/-- A genuine last digit leaves zero in every emitted path slot. -/
theorem Output.consumed (o : Output a B v) (xs : List (RouteLayer.Item a.N a.n))
    (packed : rows a = xs.map RouteLayer.pack) (depth : ∀ x ∈ xs, x.inner.length = a.j) :
    ∀ l < (answer a B).length, v (routes a B+l) = 0 := by
  intro l hl
  have len := (answer_bottom a B).2
  rw [len,LayerInit.count] at hl
  let hs : List (Chronology.Hit (bottom a).u) := LayerJoin.topHits (bottom a).table B
  have paths : WordsAt v (routes a B) (hs.map fun h =>
      (EmitPairs.route (bottom a).R (2*(bottom a).N) h : ℤ)) := o.paths
  rw [wordsAt_get paths l (by rw [List.length_map]; exact hl),List.getElem_map,
    EmitPairs.route,Nat.div_eq_of_lt (root_digit_lt xs packed depth _),Int.natCast_zero]

theorem Output.ofFn (o : Output a B v) (xs : Fin a.u → RouteLayer.Item a.N a.n)
    (packed : ∀ i, (a.R i,a.X i) = RouteLayer.pack (xs i))
    (depth : ∀ i, (xs i).inner.length = a.j) :
    let ys := (outputs (RouteKey.rowRules a.M (Shear.order a.d a.m)) (List.ofFn xs)).take B
    v 212 = (ys.length : ℤ) ∧ v 204 = ((B-ys.length : ℕ) : ℤ) ∧
    (∀ i : Fin ys.length, ∀ j : Fin a.n, v (dest a B+i.val*a.n+j.val) = ys.get i j) ∧
    (∀ i < ys.length, v (routes a B+i) = 0) := by
  have eq : rows a = (List.ofFn xs).map RouteLayer.pack := by
    rw [rows,List.map_ofFn]
    exact congrArg List.ofFn (funext packed)
  have dep : ∀ x ∈ List.ofFn xs, x.inner.length = a.j := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact depth j
  dsimp only
  rw [← ofFn_chronological B xs packed depth]
  exact ⟨o.count,o.left,o.read,o.consumed _ eq dep⟩

/-- Preparation and retrieval can also use the live pointer in 110. -/
theorem Output.lookup (o : Output a B v) :
    v 212 = ((answer a B).length : ℤ) ∧
      Edge.TableAt v (v 110).toNat (answer a B).get := by
  rw [o.base,Int.toNat_natCast]
  exact ⟨o.count,(words_iff ..).mp o.words⟩

theorem visits_eq (a : Source) :
    Peel.visits a.M (Shear.order a.d a.m) a.N a.j (rows a) =
      traffic a a.j + (bottom a).u := by
  induction level : a.j generalizing a with
  | zero => rw [Peel.visits,traffic,bottom_zero level,Nat.zero_add,rows,List.length_ofFn]
  | succ j ih =>
    have dep : (nextSource a).j = j := by rw [next_level,level,Nat.add_sub_cancel]
    have eq := next_rows a
    rw [level] at eq
    rw [Peel.visits,← eq,traffic,bottom_step level,Nat.add_assoc]
    have len : (rows a).length = a.u := List.length_ofFn ..
    rw [len]
    exact congrArg (a.u+·) (ih (nextSource a) dep)

#print axioms origin
#print axioms Guard.suffix_word
#print axioms Output.consumed
#print axioms Output.ofFn
#print axioms visits_eq

end CVPRelease.PeelRAM
