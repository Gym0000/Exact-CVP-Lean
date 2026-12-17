import ExactCVP.ReleaseLayerInitCost

/-!
# Arbitrary placement of either initializer

The narrow and full envelopes certify one and the same supported CPU
state. No bound is needed on the prefix, suffix, initial time or peak.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image, run → execute

namespace CVPRelease.LayerInit

structure Placed (P : Image) (s : CPU) (a : Source) (c t : ℕ) (b : Text)
    (post : Mem → Prop) (z : CPU) : Prop where
  pc : z.pc = s.pc+31
  returned : Groups.Returned (a.window c t) (s.pc+31) P s b (ticks a.u) (writes a) post z (ticks a.u)
  trace : EmitPairs.Trace (a.window c t) b s.mem z.mem (ticks a.u) (writes a) (schedule a)
  sameRun : Runs (a.window c t) b s.mem (ticks a.u) (writes a)
    (fun v => v = z.mem ∧ post v)
  saved : ∀ j ≤ ticks a.u, ∀ v ∈ (execute P j s).support,
    SameOutside (writes a) s.mem v.mem ∧ Preserved a s.mem v.mem ∧
    Input a v.mem ∧ v.mem 204 = s.mem 204
  observed : Chunks.Follows P s (schedule a)
  access : AccessBound P s a
  narrowSpan : Span (narrow a c t) (s.pc+31) P s z (ticks a.u)
  operands : LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s (ticks a.u) (a.stop c t)
    (operandBound a.N.size (address a c s.pc))
  charged : RouteKeysRAM.Paid P s z (ticks a.u)
  time : z.time ≤ s.time + (a.u+1)*timeRate a.N.size (address a c s.pc)

abbrev MiddlePhysical (P : Image) (s : CPU) (a : Source) :=
  Placed P s a a.u (2*a.u) middle (MiddleReady a s.mem)

abbrev RootPhysical (P : Image) (s : CPU) (a : Source) (B : ℕ) :=
  Placed P s a B (4*a.u) root (RootReady a B s.mem)

variable {a : Source} {c t B j : ℕ} {P : Image} {s z v : CPU} {b : Text} {post : Mem → Prop}

theorem place (h : Valid a) (input : Input a s.mem) (lanes : t ≤ 4*a.u)
    (size : (lowered b).size = 31)
    (build : ∀ W, Enough W a c t → SetupRun W b a s.mem post)
    (live : s.halted = false) (installed : At P s.pc (code b s.pc)) :
    ∃ z, Placed P s a c t b post z := by
  obtain ⟨m,path,value⟩ := build _ (enough_full ..)
  obtain ⟨z,mem,pc,on,all⟩ := path.steps s rfl
  subst m
  have limit : s.pc+(lowered b).size ≤ s.pc+31 := by rw [size]
  have full := all P live installed _ limit
  have prefixWrites := path.writes P s rfl live installed
  have small : Span (narrow a c t) (s.pc+31) P s z (ticks a.u) := by
    obtain ⟨_,trace,_⟩ := build _ (enough_narrow ..)
    obtain ⟨y,_,_,_,spans⟩ := trace.steps s rfl
    have narrowRun := spans P live installed _ limit
    have eq : z = y := (PMF.mem_support_pure_iff _ _).mp (by
      rw [← narrowRun.run,full.run]
      simp)
    exact eq.symm ▸ narrowRun
  refine ⟨z,pc.trans (congrArg (s.pc+·) size),
    ⟨pc,on live,full,le_rfl,full.time,value,path.frame,path.writes,prefixWrites⟩,
    path,path.toExactRun.runs ⟨rfl,value⟩,?_,path.observed P s rfl live installed,
    access_bound path live installed,small,
    small.prefix.mono le_rfl (operands_le lanes (by decide : 31 < 512)),
    RouteKeysRAM.paid_of_run full.run (on live),time_bound small lanes⟩
  intro j hj v hv
  have fr := prefixWrites.frame j hj v hv
  obtain ⟨kept,save⟩ := h.keep fr
  exact ⟨fr,kept,kept.input input,save⟩

theorem middle_placed (h : Valid a) (high : MiddleHigh a) (input : Input a s.mem)
    (live : s.halted = false) (installed : At P s.pc (code middle s.pc)) :
    ∃ z, MiddlePhysical P s a z :=
  place h input (by omega) middle_size (fun _ => middle_exact h high input) live installed

theorem root_placed (h : Valid a) (input : Input a s.mem) (quota : s.mem 204 = (B : ℤ))
    (live : s.halted = false) (installed : At P s.pc (code root s.pc)) :
    ∃ z, RootPhysical P s a B z :=
  place h input le_rfl root_size (fun _ => root_exact h input quota) live installed

theorem Placed.reserved (r : Placed P s a c t b post z) (hj : j ≤ ticks a.u)
    (hv : v ∈ (execute P j s).support) (q : ℕ) (lo : 116 ≤ q) (hi : q < 120) :
    v.mem q = s.mem q :=
  (r.saved j hj v hv).2.1 q (.inr (.inr (.inr (.inl ⟨lo,hi⟩))))

theorem Placed.high_frame (r : Placed P s a c t b post z) (hj : j ≤ ticks a.u)
    (hv : v ∈ (execute P j s).support) (q : ℕ) (high : 256 < q) (out : q ∉ rg a.ids a.u) :
    v.mem q = s.mem q := by
  rw [mem_rg] at out
  exact (r.saved j hj v hv).1 q (by rw [mem_writes]; omega)

theorem Placed.no_high_access (r : Placed P s a c t b post z)
    (empty : a.u = 0) : AtSteps P (ticks a.u) s
      (fun m op => ∀ q ∈ memoryAddresses m op, q ≤ 256) := by
  intro i hi x hx on op fetch q hq
  by_contra! high
  have hit := (r.access i hi x hx on op fetch).2.1 q hq high
  rw [mem_rg,empty] at hit
  omega

end CVPRelease.LayerInit
