import ExactCVP.ReleasePackRowsBody

/-!
# The full packer

At the outer guard j, the suffix of key slots starting at j is complete.
The unread output cells, low scratch and compiler cell have no entry
conditions. The frame is valid during execution as well as on return.
-/

namespace CVPRelease.PackRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open Split (IntTable)
open Pilot.B (KeysAt)

variable {W : Window} {m v : Memory} {src dst u d w j ids : ℕ} {X : IntTable u d}

/-- Consequences of the exact write set, at any reachable prefix. -/
structure Preserved (src dst u d : ℕ) (m v : Memory) : Prop where
  frame : SameOutside (packWrites dst u) m v
  source : ∀ a ∈ rg src (u*d), v a = m a
  unused : ∀ a, 256 < a → a ∉ rg dst u → v a = m a
  descriptors : ∀ a, 210 ≤ a → a < 256 → v a = m a
  ids : v 201 = m 201
  result : v 204 = m 204

theorem preserved (lay : Layout W src dst u d) (fr : SameOutside (packWrites dst u) m v) :
    Preserved src dst u d m v := by
  have high := lay.destHigh
  have unused : ∀ a, 256 < a → a ∉ rg dst u → v a = m a := by
    intro a ha free
    rw [mem_rg] at free
    exact fr _ (by rw [mem_packWrites]; omega)
  refine ⟨fr, ?_, unused, ?_, fr 201 (by rw [mem_packWrites]; omega),
    fr 204 (by rw [mem_packWrites]; omega)⟩
  · intro a ha
    have lo := lay.sourceHigh
    have mem := mem_rg.mp ha
    exact unused a (by omega) (Finset.disjoint_left.mp lay.separate ha)
  · intro a lo hi
    exact fr a (by rw [mem_packWrites]; omega)

structure Filling (src dst w : ℕ) (X : IntTable u d) (j : ℕ) (m : Memory) : Prop where
  input : Input src dst w X m
  ready : Ready m dst u d w
  count : m 20 = (j : ℤ)
  data : ∀ i : Fin u, j ≤ i.val → m (dst+i.val) = (keys w X i : ℤ)

theorem Filling.control (s : Filling src dst w X j m) (lay : Layout W src dst u d) :
    Filling src dst w X j (m.update ctl 1) := by
  have ctrl : ctl ∈ rowWrites ∪ rg dst u := Finset.mem_union_left _ (by decide)
  have fr := (SameOutside.refl _ m).update ctrl 1
  refine ⟨s.input.keep lay (fr.mono Finset.subset_union_right), s.ready.keep lay.destHigh fr,
    by simp [Finsupp.update_apply, show ctl = 256 from rfl, s.count], ?_⟩
  intro i hi
  have high := lay.destHigh
  have ne : dst+i.val ≠ ctl := by change dst+i.val ≠ 256; omega
  simp [Finsupp.update_apply, ne, s.data i hi]

theorem Filling.round (s : Filling src dst w X (j+1) m) (lay : Layout W src dst u d)
    (hx : Edge.FitsTable w X) (wide : wordWidth w d ≤ (W.env 0).width) (hj : j < u) :
    ∃ v, ExactRun W rowBody m v (bodyTicks d) (rowWrites ∪ rg dst u) ∧
      Filling src dst w X j v := by
  let i : Fin u := ⟨j, hj⟩
  obtain ⟨v, body, count, val⟩ := body_exact i lay s.input s.ready s.count hx wide
  have path := body.enlarge (slot_subset dst i)
  refine ⟨v, path, s.input.keep lay (path.frame.mono Finset.subset_union_right),
    s.ready.keep lay.destHigh path.frame, count, ?_⟩
  intro k hk
  by_cases e : k.val = j
  · have same : k = i := Fin.ext e
    rw [same]
    exact val
  · have high := lay.destHigh
    have skip : dst+k.val ∉ slotWrites dst i.val := by
      rw [slotWrites, Finset.mem_insert, mem_row]
      change ¬(dst+k.val = dst+j ∨ _)
      omega
    exact (body.frame _ skip).trans (s.data k (by omega))

/-- The returned high words, the exact radix entry registers and the
row equality test are all facts about this same physical memory. -/
structure Packed (before : Memory) (src dst w : ℕ) (X : IntTable u d) (v : Memory) : Prop where
  saved : Preserved src dst u d before v
  input : Input src dst w X v
  ready : Ready v dst u d w
  keysAt : KeysAt v dst (keys w X)
  range : ∀ i : Fin u, 0 ≤ v (dst+i.val) ∧ v (dst+i.val) < (2 : ℤ)^keyBits w d
  equal : ∀ i j : Fin u, v (dst+i.val) = v (dst+j.val) ↔ X i = X j
  done : v 20 = 0
  control : v ctl = 1

theorem Packed.radixArgs (h : Packed m src dst w X v) (ptr : m 201 = (ids : ℤ)) :
    Radix.Args v dst ids u 1 :=
  ⟨h.ready.dest, h.saved.ids.trans ptr, h.ready.rows, h.ready.one⟩

/-- Exact execution, including all three loop exits and the physical setup. -/
theorem pack_exact (lay : Layout W src dst u d) (input : Input src dst w X m)
    (hx : Edge.FitsTable w X) (wide : wordWidth w d ≤ (W.env 0).width) :
    ∃ v, ExactRun W packRows m v (packTicks u d w) (packWrites dst u) ∧
      Packed m src dst w X v := by
  obtain ⟨s, setup, ready, count⟩ := setup_exact lay input.args wide
  have first := setup.enlarge (show setupWrites ⊆ packWrites dst u from Finset.subset_union_left)
  have start : Filling src dst w X u s :=
    ⟨input.keep lay first.frame, ready, count, fun i hi => by omega⟩
  have ctrl : ctl ∈ rowWrites ∪ rg dst u := Finset.mem_union_left _ (by decide)
  obtain ⟨v, loop, post, control⟩ := ExactRun.countdown (r := 20) (b := rowBody)
    (I := Filling src dst w X) (ticks := bodyTicks d) lay.room ctrl lay.count
    (fun _ _ inv => inv.count) (fun _ _ inv => inv.control lay)
    (fun _ _ hj inv => inv.round lay hx wide hj) start
  have path := first.seq (loop.enlarge Finset.subset_union_right)
  have atKeys : KeysAt v dst (keys w X) := fun i => post.data i (Nat.zero_le _)
  refine ⟨v, path, preserved lay path.frame, post.input, post.ready, atKeys,
    ?_, ?_, by simpa using post.count, control⟩
  · intro i
    rw [atKeys i]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast keys_lt hx i⟩
  · intro i j
    rw [atKeys i, atKeys j, Int.ofNat_inj]
    exact keys_eq_iff hx i j

/-- Composable contract with the exact budget and a real write prefix. -/
theorem pack_run (lay : Layout W src dst u d) (input : Input src dst w X m)
    (hx : Edge.FitsTable w X) (wide : wordWidth w d ≤ (W.env 0).width) :
    Runs W packRows m (packTicks u d w) (packWrites dst u) (Packed m src dst w X) := by
  obtain ⟨_, path, result⟩ := pack_exact lay input hx wide
  exact path.runs result

theorem pack_run_bound (lay : Layout W src dst u d) (input : Input src dst w X m)
    (hx : Edge.FitsTable w X) (wide : wordWidth w d ≤ (W.env 0).width) :
    Runs W packRows m (15 * (1+w+u*(d+1))) (packWrites dst u) (Packed m src dst w X) :=
  (pack_run lay input hx wide).mono (Finset.Subset.refl _) (pack_rate u d w).2 (fun _ _ h => h)

/-- A direct interface to signed cells in entry memory. -/
theorem pack_from_memory (lay : Layout W src dst u d) (args : Args m src dst u d w)
    (hx : ∀ k < u*d, |m (src+k)| < (2 : ℤ)^w) (wide : wordWidth w d ≤ (W.env 0).width) :
    Runs W packRows m (packTicks u d w) (packWrites dst u)
      (Packed m src dst w (Edge.tableView m src u d)) := by
  have hw : Edge.RegionFits m src (u*d) w := fun k hk => fits_iff.mpr (hx k hk)
  exact pack_run lay ⟨args, fun _ _ => rfl⟩ hw.rows wide

/-- At an arbitrary caller PC the deterministic run falls through, with a
charged time bound and the full source and descriptor frame at every tick. -/
theorem pack_placed (lay : Layout W src dst u d) (input : Input src dst w X m)
    (hx : Edge.FitsTable w X) (wide : wordWidth w d ≤ (W.env 0).width)
    (P : Program) (s : State) (hm : s.mem = m) (live : s.halted = false)
    (code : At P s.pc (program s.pc)) (L : ℕ) (limit : s.pc + 40 ≤ L) :
    ∃ z : State, run P (packTicks u d w) s = PMF.pure z ∧
      z.pc = s.pc + 40 ∧ z.halted = false ∧ Packed m src dst w X z.mem ∧
      Span W L P s z (packTicks u d w) ∧
      z.time ≤ s.time + W.unit L * packTicks u d w ∧
      WritePrefix P s (packTicks u d w) (packWrites dst u) ∧
      ∀ k ≤ packTicks u d w, ∀ v ∈ (run P k s).support, Preserved src dst u d m v.mem := by
  obtain ⟨_, path, result⟩ := pack_exact lay input hx wide
  obtain ⟨z, pc, running, post, span, cost, writes, frame⟩ :=
    path.placed (post := Packed m src dst w X) result P s hm live code L limit
  exact ⟨z, span.run, pc, running, post, span, cost, writes,
    fun k hk v hv => preserved lay (frame k hk v hv)⟩

#print axioms pack_exact
#print axioms pack_run
#print axioms pack_from_memory
#print axioms pack_placed

end CVPRelease.PackRows
