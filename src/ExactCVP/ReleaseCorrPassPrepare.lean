import ExactCVP.ReleaseCorrPassZero

/-! # From the eleven original arguments to the live batch entry -/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Program State Memory run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_seq)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Correction (count)
open Edge (ExactRun)
open CorrInit (Config Installed zeroText zeroTicks zeroWrites)
open CorrBatch (Rows Args)

variable {m n a q : ℕ} {p : Config} {u v w : Memory} {B : Basis m n}
  {t : Fin m → ℚ} {us R : List (Coeff n)} {P : Program} {s y z : State}

/-- Register transfer and resident memory at the same instant. -/
structure Prepared (p : Config) (B : Basis m n) (t : Fin m → ℚ) (us R : List (Coeff n))
    (a q : ℕ) (u : Memory) : Prop where
  installed : Installed p B t 0 us u
  args : Args a R.length q u
  roots : Rows u a R

theorem prepare_eq (e : ℕ) : prepare e = fragment ctl (lowered prepText) e := by
  change _ = fragment ctl (.seq (lowered zeroText) (lowered adapterText)) e
  rw [fragment_seq, CorrInit.zero_size]
  rfl

theorem Entry.keep (h : Entry p B t us R a q u)
    (fr : SameOutside (zeroWrites p (count us) n) u v) :
    Ports a R.length q v ∧ Rows v a R := by
  have keep := fr.mono h.raw.space.zero_sub
  have lo := h.raw.space.high
  have bound := h.raw.space.bounds
  have base : p.base ≤ p.desc (count us) := Nat.le_add_right ..
  have src := h.buffers.input
  have stop := h.buffers.inputEnd
  have gap (i : ℕ) (hi : 30 ≤ i) (lt : i < p.base) (ctrl : i ≠ 256) : v i = u i :=
    keep i (by rw [CorrInit.mem_jointWrites]; omega)
  exact ⟨⟨(gap 108 (by decide) (by omega) (by decide)).trans h.ports.roots,
    (gap 109 (by decide) (by omega) (by decide)).trans h.ports.length,
    (gap 110 (by decide) (by omega) (by decide)).trans h.ports.dest⟩,
    h.roots.keep (fun i _ _ => gap i (by omega) (by omega) (by omega))⟩

theorem Entry.transferred (h : Entry p B t us R a q u)
    (fr : SameOutside (zeroWrites p (count us) n) u v) (inst : Installed p B t 0 us v)
    (last : SameOutside (rg 100 3) v w) (args : Args a R.length q w) :
    Prepared p B t us R a q w := by
  have high := inst.space.high
  have lo := h.buffers.input
  refine ⟨⟨inst.space, CorrBatch.keep_ready inst.ready ?_ ?_,
    (last 28 (by rw [mem_rg]; omega)).trans inst.cap, inst.room⟩, args,
    (h.keep fr).2.keep ?_⟩
  all_goals intros; apply last; rw [mem_rg]; omega

/-- Both exact paths, with a shared intermediate memory. -/
theorem prep_exact (h : Entry p B t us R a q u) :
    ∃ v w, ExactRun (p.window m) zeroText u v (zeroTicks n) (zeroWrites p (count us) n) ∧
      v 11 = 0 ∧ ExactRun (prepWindow p m R.length) adapterText v w 3 (rg 100 3) ∧
      Prepared p B t us R a q w := by
  obtain ⟨v, first, inst, zero⟩ := zero_cursor h.raw
  have hi : p.base ≤ (prepWindow p m R.length).hi := by
    have := h.raw.space.bounds
    have := h.raw.space.limit.2.1
    change p.base ≤ (p.window m).hi
    unfold CorrInit.Config.desc at *
    omega
  have src := h.buffers.inputEnd
  have dst := h.buffers.outputEnd
  have high := h.raw.space.high
  obtain ⟨second, args⟩ := adapter_exact (W := prepWindow p m R.length) (h.keep first.frame).1
    zero (by omega) (by omega) (by omega) le_rfl
  exact ⟨v, _, first, zero, second, h.transferred first.frame inst second.frame args⟩

/-- One structured text with an exact number of ticks on all inputs. -/
theorem prep_runs (h : Entry p B t us R a q u) :
    Runs (prepWindow p m R.length) prepText u (prepTicks n) (prepWrites p (count us) n)
      (Prepared p B t us R a q) := by
  obtain ⟨_, _, first, _, last, post⟩ := prep_exact h
  have path : ExactRun (prepWindow p m R.length) prepText u _ (prepTicks n)
      (prepWrites p (count us) n) :=
    ((widen_zero first R.length).enlarge Finset.subset_union_left).seq
      (last.enlarge Finset.subset_union_right)
  exact path.runs post

/-- The placed initializer retains its original price and log. The three
following instructions also have their own span at the physical PC. -/
structure Preparation (p : Config) (B : Basis m n) (t : Fin m → ℚ) (us R : List (Coeff n))
    (a q : ℕ) (P : Program) (s y z : State) : Prop where
  first : CorrInit.Zeroed p B t us P s y
  cursor : y.mem 11 = 0
  transfer : ExactRun (prepWindow p m R.length) adapterText y.mem z.mem 3 (rg 100 3)
  span : Span (prepWindow p m R.length) (s.pc+61) P y z 3
  pc : z.pc = s.pc+61
  live : z.halted = false
  output : Prepared p B t us R a q z.mem
  path : ExactRun (prepWindow p m R.length) prepText s.mem z.mem (prepTicks n)
    (prepWrites p (count us) n)

theorem prep_placed (h : Entry p B t us R a q s.mem) (live : s.halted = false)
    (place : At P s.pc (prepare s.pc)) :
    ∃ y z, Preparation p B t us R a q P s y z := by
  obtain ⟨v, w, first, zero, last, post⟩ := prep_exact h
  obtain ⟨y, init⟩ := CorrInit.zero_placed h.raw live place.left
  obtain ⟨y', hv, _, _, hosts⟩ := first.steps s rfl
  have eq := Correction.pure_eq (init.law.symm.trans (hosts P live place.left _ le_rfl).run)
  subst y' v
  obtain ⟨z, hw, pc, running, spans⟩ := last.steps y rfl
  subst w
  have start : y.pc = s.pc+58 := init.pc
  have code : At P y.pc (adapter y.pc) := by
    rw [start]
    have right := place.right
    rw [CorrInit.zero_length] at right
    exact right
  have endPC : y.pc + (lowered adapterText).size = s.pc+61 := by rw [start]; rfl
  exact ⟨y, z, init, zero, last, spans P init.live code _ endPC.le, pc.trans endPC,
    running init.live, post, ((widen_zero first R.length).enlarge Finset.subset_union_left).seq
      (last.enlarge Finset.subset_union_right)⟩

#print axioms prepare_eq
#print axioms prep_runs
#print axioms prep_placed

end CVPRelease.CorrPass
