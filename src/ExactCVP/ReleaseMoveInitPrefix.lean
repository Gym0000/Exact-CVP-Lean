import ExactCVP.ReleaseMoveInitPhysical

/-!
# Resources and frame at every intermediate step

The random writer has a common exact endpoint. From there the plan has
a separate exact endpoint for each sample. No bound on a prefix of one
sample is applied to a caller continuation reached earlier on another.
-/

namespace CVPRelease.MoveInit

open LinftySVP.Algorithm (Memory Program State run run_add run_one run_support_extend step space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib.Compose (frame_union_trans)
open TapeRAM (tapeTicks tapeOut baseline)

variable {P : Program} {s z t v : State} {d p n H j k : ℕ} {A : Spec.Basis d n}
  {x : NetTape.Tape n H}

/-- Transfer a local operand certificate from the truncated host. An attempt
to fetch past its end would contradict the live-prefix proof in that host. -/
private theorem transfer {limit cells b : ℕ}
    (live : ∀ i ≤ k, ∀ u ∈ (run (P.take limit) i s).support, u.halted = false)
    (bounds : PrefixBounds (P.take limit) s k cells b) : PrefixBounds P s k cells b := by
  let B := P.take limit
  have inside (i : ℕ) (hi : i < k) (u : State) (hu : u ∈ (run B i s).support) :
      u.pc < limit := by
    by_contra! ge
    have miss : B[u.pc]? = none := List.getElem?_eq_none (by simp [B]; omega)
    have on := live i hi.le u hu
    have stop : step B u = PMF.pure {u with halted := true} := by
      simp [step, FasterSVP.RAM.step, on, miss]
    have halt : {u with halted := true} ∈ (run B (i+1) s).support := by
      rw [run_add, PMF.mem_support_bind_iff]
      exact ⟨u,hu,by rw [run_one,stop,PMF.mem_support_pure_iff]⟩
    exact Bool.noConfusion (live _ hi _ halt)
  have shadow (i : ℕ) (hi : i ≤ k) (u : State) (hu : u ∈ (run P i s).support) :
      u ∈ (run B i s).support := by
    induction i generalizing u with
    | zero => exact hu
    | succ i ih =>
      rw [run_add, PMF.mem_support_bind_iff] at hu ⊢
      obtain ⟨y,hy,hu⟩ := hu
      have copy := ih (by omega) y hy
      have eq : B[y.pc]? = P[y.pc]? := by simp [B,inside i hi y copy]
      refine ⟨y,copy,?_⟩
      rw [run_one] at hu ⊢
      simpa only [step, FasterSVP.RAM.step, eq] using hu
  intro i hi u hu on op fetch
  have copy := shadow i hi.le u hu
  exact bounds i hi u copy on op (by simpa [inside i hi u copy] using fetch)

/-- Width used for the whole image, including every relocated jump. -/
def totalWidth (p n H pc : ℕ) := ((window p n H).env (pc+336)).width

theorem totalWidth_le (p n H pc : ℕ) :
    totalWidth p n H pc ≤ n*(H+17) + 3*(H+17) + 2 +
      addressPoly p.size n.size H.size pc.size + 2 :=
  Nat.add_le_add_right (Nat.add_le_add_left (address_bound p n H pc le_rfl) _) _

/-- A resource statement independent of the initial peak invariant. -/
structure During (s v : State) (p n H : ℕ) : Prop where
  high : 258 ≤ p
  live : v.halted = false
  frame : SameOutside (totalWrites p n H) s.mem v.mem
  time : v.time ≤ s.time + totalCost p n H s.pc
  growth : baseline v + 2*s.time ≤ baseline s + 2*v.time

theorem During.preserved (h : During s v p n H) :
    (∀ a, 100 ≤ a → a < 200 → v.mem a = s.mem a) ∧
    (∀ a, 257 ≤ a → (a < p ∨ next p n H ≤ a) → v.mem a = s.mem a) :=
  protected_cells h.high h.frame

theorem During.polynomial (h : During s v p n H) :
    let T := timePoly p.size n.size H.size s.pc.size n H
    v.time ≤ s.time + T ∧ v.peak ≤ baseline s + 2*T ∧ space v.mem ≤ baseline s + 2*T := by
  intro T
  have time : v.time ≤ s.time + T := h.time.trans (Nat.add_le_add_left (totalCost_le ..) _)
  have growth := h.growth
  have endBound : baseline v ≤ baseline s + 2*T := by omega
  exact ⟨time,(le_max_left ..).trans endBound,(le_max_right ..).trans endBound⟩

namespace Site

variable (g : Site P s z p n H)
include g

theorem writer_bounds :
    PrefixBounds P z (tapeTicks (NetTape.length n H)) (next p n H) (totalWidth p n H s.pc) := by
  have here := g.draw
  unfold MoveDraw.code at here
  have short : At (P.take (s.pc+336)) z.pc (TapeRAM.image TapeRAM.tapeText z.pc) := by
    intro i hi
    have fit : z.pc+i < s.pc+336 := by
      rw [TapeRAM.image,LinftySVP.Algorithm.Structured.fragment_length,TapeRAM.tape_size] at hi
      have pc : z.pc = s.pc+25 := g.init.pc
      omega
    simpa [fit] using here.left i hi
  have tiny := TapeRAM.tape_run g.init.high (layout g.init.high).front.fit
    g.init.result.tape g.init.live short
  apply transfer (limit := s.pc+336) (fun i hi u hu => (tiny.call.prefix_safe hi hu).1)
  apply tiny.call.bounds.mono le_rfl
  have le : (P.take (s.pc+336)).length ≤ s.pc+336 := by simp
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.size_le_size (max_le_max le_rfl le)) _) _

theorem front_bounds :
    PrefixBounds P s (frontTicks n H) (next p n H) (totalWidth p n H s.pc) := by
  have a := g.init.span (s.pc+336) (by rw [size]; omega)
  have b : PrefixBounds P s (ticks H) (next p n H) (totalWidth p n H s.pc) :=
    a.prefix.mono le_rfl (by
      simp only [totalWidth, Window.env, initWindow, window]
      omega)
  apply b.append a.run
  intro u hu
  obtain rfl := (PMF.mem_support_pure_iff ..).mp hu
  exact g.writer_bounds

theorem tail_bounds (f : Tail P z t p A x k) :
    PrefixBounds P (tapeOut z x) k (next p n H) (totalWidth p n H s.pc) := by
  have pc : z.pc = s.pc+25 := g.init.pc
  have bound := f.span.prefix
  rw [pc] at bound
  exact bound

theorem during_front (hj : j ≤ frontTicks n H) (hv : v ∈ (run P j s).support) :
    During s v p n H := by
  obtain ⟨u,hu,tail⟩ := run_support_extend P s v hj hv
  rw [g.law] at hu
  obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
  refine ⟨g.init.high,?_,(g.front_prefix.frame _ hj _ hv).mono Finset.subset_union_left,
    ?_,TapeRAM.run_growth hv⟩
  · by_contra off
    rw [LinftySVP.Algorithm.run_halted _ _ _ (Bool.eq_true_of_not_eq_false off),
      PMF.mem_support_pure_iff] at tail
    exact off (tail ▸ g.gen.call.live a)
  · have pc : z.pc = s.pc+25 := g.init.pc
    have pay := Nat.mul_le_mul (unit_mono (window p n H) (show z.pc+15 ≤ s.pc+336 by omega))
      (show tapeTicks (NetTape.length n H) ≤ MoveDraw.ticks n H from Nat.le_add_right ..)
    have := g.init.time
    have := g.writer_time a
    have := KernelRAM.elapsed tail
    unfold totalCost
    omega

theorem during_tail (f : Tail P z t p A x k) (hj : j ≤ k)
    (hv : v ∈ (run P j (tapeOut z x)).support) :
    During s v p n H ∧ Saved p n H v.mem ∧ TapeRAM.Resident v.mem p x := by
  have seen : tapeOut z x ∈ (run P (frontTicks n H) s).support := by
    rw [frontTicks,g.init.resume]
    exact g.gen.call.physical (TapeRAM.tapeLaw_mem _)
  have actual : v ∈ (run P (frontTicks n H + j) s).support := by
    rw [run_add, PMF.mem_support_bind_iff]
    exact ⟨_,seen,hv⟩
  have fr := (g.plan_prefix f).frame _ hj _ hv
  obtain ⟨u,hu,tail⟩ := run_support_extend P (tapeOut z x) v hj hv
  rw [f.span.run,PMF.mem_support_pure_iff] at hu
  subst u
  exact ⟨⟨g.init.high,MatVec.live_prefix f.span.run f.live hj hv,
    frame_union_trans (g.front_prefix.frame _ le_rfl _ seen) fr,
    (KernelRAM.elapsed tail).trans (g.return_time f),TapeRAM.run_growth actual⟩,
    (g.saved x).keep g.init.high fr,keep_tape g.init.high (g.gen.resident x) fr⟩

end Site

#print axioms Site.front_bounds
#print axioms Site.tail_bounds
#print axioms Site.during_front
#print axioms Site.during_tail
#print axioms During.polynomial
end CVPRelease.MoveInit
