import ExactCVP.ReleaseAppendRootsBoundary

/-! # Observation by chronological occurrence, including repeated records -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.AppendRoots
open CVP.IntegerAveraging
open LayerInit (Source Valid)
open EmitPairs (Trace forward)
open Edge (Log ExactRun loopLog)
open Chunks (Access blockLog indirect)
open PeelRAM (answer dest routes firstFree bottom)

variable {a : Source} {B base left old pc k j q : ℕ} {xs : List (Vec a.n)}
  {m v : Mem} {P : Image} {s z y : CPU}

theorem Result.duplicate (r : Result a B base left xs m v)
    (i j : Fin (answer a B).length) (different : i ≠ j)
    (same : (answer a B).get i = (answer a B).get j) :
    xs.length+i.val ≠ xs.length+j.val ∧
    ∀ k : Fin a.n, v (base+(xs.length+i.val)*a.n+k.val) =
      v (base+(xs.length+j.val)*a.n+k.val) := by
  refine ⟨fun eq => different (Fin.ext (Nat.add_left_cancel eq)),?_⟩
  intro k
  rw [r.read,r.read,same]

/-- An online call may reserve only the number of actual rows. Retaining
the original arrays also retains the complete peel output at return. -/
theorem online_spec (valid : Valid a) (high : 258 ≤ a.p) (input : LayerInit.Input a s.mem)
    (quota : s.mem 116 = (B : ℤ)) (c : Controller base (left+1) xs s.mem)
    (records : List (RouteLayer.Item a.N a.n))
    (packed : PeelRAM.rows a = records.map RouteLayer.pack)
    (depth : ∀ x ∈ records, x.inner.length = a.j)
    (reserve : Below a (cursor base (xs++(CVP.PairStream.outputs
      (RouteKey.rowRules a.M (Shear.order a.d a.m)) records).take B)))
    (live : s.halted = false) (installed : At P s.pc (combinedCode s.pc)) :
    let ys := (CVP.PairStream.outputs (RouteKey.rowRules a.M (Shear.order a.d a.m)) records).take B
    ∃ w z k, Linked P a B base left xs s w z k ∧ answer a B = ys ∧
      execute P k s = PMF.pure w ∧ w.pc = s.pc+944 ∧
      execute P (k+ticks (ys.length*a.n)) s = PMF.pure z ∧ z.pc = s.pc+964 ∧ z.halted = false ∧
      PeelRAM.Output a B z.mem ∧ PeelRAM.readback a.n z.mem = ys ∧
      Controller base left (xs++ys) z.mem ∧ readback a.n z.mem = xs++ys ∧
      WordsAt z.mem base (cw xs) ∧ WordsAt z.mem (cursor base xs) (cw ys) ∧
      (∀ i : Fin ys.length, ∀ j : Fin a.n,
        z.mem (base+(xs.length+i.val)*a.n+j.val) = ys.get i j) ∧
      z.mem 117 = s.mem 117 + (ys.length : ℤ) ∧ z.mem 119 = s.mem 119 - 1 ∧
      (∀ i < ys.length, z.mem (routes a B+i) = 0) ∧
      z.time ≤ w.time + charge ys.length a.n a.table.coeffBits xs.length left
        (PeelRAM.address a B w.pc) ∧ z.time ≤ s.time + combinedTime a B xs.length left s.pc := by
  intro ys
  have eq : answer a B = ys := PeelRAM.chronological B records packed depth
  have below : Below a (cursor base (xs++answer a B)) := by rw [eq]; exact reserve
  obtain ⟨w,z,k,r⟩ := link valid high input quota c below.room live installed
  have o := r.output below
  have result := r.returned.value
  rw [← eq]
  refine ⟨w,z,k,r,rfl,r.peel.returned.span.run,r.peel.returned.pc,r.returned.span.run,
    r.returned.pc,r.returned.live,o,o.readback_eq,result.controller,result.controller.read,
    result.prior,result.fresh,result.read,?_,?_,o.consumed records packed depth,
    r.collector.time,r.time⟩
  · rw [result.copied.stored,c.stored,Nat.cast_add]
  · rw [result.copied.pending,c.remaining]; omega

namespace Forest

/-- The record count, branching factor, depth and matrix may vary
from one chronological tree to the next. -/
inductive Online : {n : ℕ} → Tree n → List (Vec n) → Prop where
  | records {a : Source} {B : ℕ} (rs : List (RouteLayer.Item a.N a.n))
      (packed : PeelRAM.rows a = rs.map RouteLayer.pack)
      (depth : ∀ x ∈ rs, x.inner.length = a.j) :
      Online (.mk a B)
        ((CVP.PairStream.outputs (RouteKey.rowRules a.M (Shear.order a.d a.m)) rs).take B)

variable {n : ℕ} {ts : List (Tree n)} {lists : List (List (Vec n))}

theorem Online.eq {t : Tree n} {ys : List (Vec n)} (h : Online t ys) : t.roots = ys := by
  cases h with
  | records rs packed depth => exact PeelRAM.chronological _ rs packed depth

theorem online_roots (h : List.Forall₂ Online ts lists) : ts.map Tree.roots = lists := by
  induction h with
  | nil => rfl
  | cons head _ ih => rw [List.map_cons,head.eq,ih]

theorem Execution.online {prior : List (Vec n)} (r : Execution P base prior ts s z k)
    (h : List.Forall₂ Online ts lists) :
    Controller base 0 (prior++lists.flatten) z.mem ∧
    readback n z.mem = prior++lists.flatten ∧
    z.mem 117 = ((prior.length+lists.flatten.length : ℕ) : ℤ) ∧ z.mem 119 = 0 := by
  have out := r.result
  rw [roots,online_roots h] at out
  exact ⟨out,out.read,by rw [out.stored,List.length_append],out.remaining⟩

end Forest

#print axioms Forest.Online.eq
#print axioms Result.duplicate
#print axioms online_spec
#print axioms Forest.online_roots
#print axioms Forest.Execution.online

end CVPRelease.AppendRoots
