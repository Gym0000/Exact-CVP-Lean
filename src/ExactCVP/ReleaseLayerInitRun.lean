import ExactCVP.ReleaseLayerInitHeaders

/-!
# Exact setup runs

The result exposes the input to the existing sort and join, the separate
first-free address and the words that are still live at this boundary.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem

namespace CVPRelease.LayerInit
open EmitPairs (Trace)

structure Prepared (a : Source) (c t : ℕ) (m v : Mem) : Prop where
  entry : LayerJoin.Entry a.table (a.buffers c t) a.N (List.finRange a.u) v
  endPtr : v 115 = (a.stop c t : ℤ)
  ids : ∀ i < a.u, v (a.ids+i) = (i : ℤ)
  capacity : v 25 = (c : ℤ)
  lanes : v 26 = (t : ℤ)
  stride : v 24 = (a.n : ℤ)
  done : v 22 = 0
  ctrl : v ctl = 1
  kept : Preserved a m v
  input : Input a v
  saved : v 204 = m 204

structure MiddleReady (a : Source) (m v : Mem) : Prop extends Prepared a a.u (2*a.u) m v where
  space : LayerJoin.MiddleSpace a.midWindow a.table a.mid a.N

structure RootReady (a : Source) (B : ℕ) (m v : Mem) : Prop extends Prepared a B (4*a.u) m v where
  space : LayerJoin.RootSpace (a.topWindow B) a.table (a.top B) a.N B
  quota : v 204 = (B : ℤ)

/-- Includes an exact step count, all prefix writes and the actual
indirect-access log. The postcondition refers to that very execution. -/
def SetupRun (W : Window) (b : Text) (a : Source) (m : Mem) (post : Mem → Prop) :=
  ∃ v, Trace W b m v (ticks a.u) (writes a) (schedule a) ∧ post v

variable {W : Window} {a : Source} {m v : Mem} {c t B : ℕ} {ops : Ops}
  {b : Text} {post : Mem → Prop}

theorem SetupRun.runs (r : SetupRun W b a m post) :
    Runs W b m (ticks a.u) (writes a) post := by
  obtain ⟨_,path,value⟩ := r
  exact path.toExactRun.runs value

theorem setup_exact (h : Valid a) (input : Input a m) (e : Enough W a c t)
    (select : Selects W a c t ops m) :
    SetupRun W (.seq (headers ops) fill) a m (Prepared a c t m) := by
  obtain ⟨s,head,r⟩ := headers_exact h input e select
  have last : a.ids+a.u ≤ W.hi := (a.idsEnd c t).trans e.last
  obtain ⟨v,loop,done,exit,ids,words⟩ := fill_exact h.ids last
    r.bases.ids r.shape.one r.shape.count
  have trace := (head.enlarge (Finset.subset_union_left (s₂ := fillWrites a.ids a.u))).seq
    (loop.enlarge Finset.subset_union_right)
  obtain ⟨kept,save⟩ := h.keep trace.frame
  have finalInput := kept.input input
  obtain ⟨entry,stop⟩ := r.after_fill h finalInput loop.frame words
  have high := h.ids
  have reg (q : ℕ) (lo : 24 ≤ q) (hi : q ≤ 26) : v q = s q :=
    loop.frame q (by simp only [fillWrites,Finset.mem_union,mem_loop,mem_rg]; omega)
  exact ⟨v,trace,entry,stop,ids,(reg _ (by decide) (by decide)).trans r.cap.1,
    (reg _ (by decide) (by decide)).trans r.cap.2,(reg _ (by decide) (by decide)).trans r.shape.stride,
    done,exit,kept,finalInput,save⟩

theorem middle_exact (h : Valid a) (high : MiddleHigh a) (input : Input a m)
    (e : Enough W a a.u (2*a.u)) : SetupRun W middle a m (MiddleReady a m) := by
  obtain ⟨v,trace,res⟩ := setup_exact h input e (select_middle h e)
  exact ⟨v,trace,res,middle_space h high⟩

theorem root_exact (h : Valid a) (input : Input a m) (quota : m 204 = (B : ℤ))
    (e : Enough W a B (4*a.u)) : SetupRun W root a m (RootReady a B m) := by
  obtain ⟨v,trace,res⟩ := setup_exact h input e (select_root h e quota)
  exact ⟨v,trace,res,root_space h B,res.saved.trans quota⟩

/-- The code does not inspect the level. This middle entry is valid for
any level, including the empty-table branch. -/
theorem middle_run (h : Valid a) (high : MiddleHigh a) (input : Input a m) :
    Runs a.midWindow middle m (ticks a.u) (writes a) (MiddleReady a m) :=
  (middle_exact h high input (enough_full ..)).runs

theorem root_run (h : Valid a) (input : Input a m) (quota : m 204 = (B : ℤ)) :
    Runs (a.topWindow B) root m (ticks a.u) (writes a) (RootReady a B m) :=
  (root_exact h input quota (enough_full ..)).runs

theorem middle_positive (h : Valid a) (pos : 0 < a.u) (input : Input a m) :
    Runs a.midWindow middle m (6*a.u+26) (writes a) (MiddleReady a m) := by
  rw [show 6*a.u+26 = ticks a.u by unfold ticks; omega]
  exact middle_run h (h.nonempty pos) input

theorem root_positive (h : Valid a) (pos : 0 < a.u) (input : Input a m)
    (quota : m 204 = (B : ℤ)) :
    Runs (a.topWindow B) root m (ticks a.u) (writes a)
      (fun v => RootReady a B m v ∧ v a.ids = 0 ∧ v (a.ids+(a.u-1)) = ((a.u-1 : ℕ) : ℤ)) := by
  apply (root_run h input quota).result
  intro v _ result
  exact ⟨result,result.ids 0 pos,result.ids _ (by omega)⟩

theorem middle_zero (h : Valid a) (high : MiddleHigh a) (empty : a.u = 0) (input : Input a m) :
    Runs a.midWindow middle m 26 (writes a) (fun v =>
      MiddleReady a m v ∧ v 115 = ((a.p+a.n : ℕ) : ℤ) ∧ ∀ q > 256, v q = m q) := by
  have r := middle_run h high input
  rw [show ticks a.u = 26 by rw [empty]; rfl] at r
  apply r.result
  intro v fr res
  refine ⟨res,res.endPtr.trans ?_,?_⟩
  · rw [Source.cells,empty]
    simp
  · intro q hq
    exact fr _ (by rw [mem_writes,empty]; omega)

theorem root_zero (h : Valid a) (empty : a.u = 0) (input : Input a m)
    (quota : m 204 = (B : ℤ)) :
    Runs (a.topWindow B) root m 26 (writes a) (fun v =>
      RootReady a B m v ∧ v 115 = ((a.p+a.n+B*(a.n+4) : ℕ) : ℤ) ∧
      ∀ q > 256, v q = m q) := by
  have r := root_run h input quota
  rw [show ticks a.u = 26 by rw [empty]; rfl] at r
  apply r.result
  intro v fr res
  refine ⟨res,res.endPtr.trans ?_,?_⟩
  · change ((a.topWindow B).hi : ℤ) = _
    rw [Source.root_cells,empty]
    simp
  · intro q hq
    exact fr _ (by rw [mem_writes,empty]; omega)

end CVPRelease.LayerInit
