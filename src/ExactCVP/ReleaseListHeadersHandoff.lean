import ExactCVP.ReleaseListHeadersLoad

/-!
# Exact preservation hypotheses and charged warm handoff

The general warm theorem permits replacement of the dynamic arguments.
The specialization here also supports a caller that simply keeps the live
words and changes the frontier. Both forms allow arbitrary allocation gaps.
-/
namespace CVPRelease.ListHeaders

open LinftySVP.Algorithm (Memory State Program)
open Spec (Basis cvpBits)
open HotSetup (Ready finish Entry)
open TapeRAM (Tape)
open WarmClear (scaleAt)
open CVPBase.Distance (denominator)
open FlagImage (Local Stage)

variable {m n p f b : ℕ} {B : Basis m n} {t : Fin m → ℚ} {w : Tape n}
  {x z y u : State} {s v : Memory} {side : Side} {c : Call} {P : Program}

/-- The exact inherited registers when only 212 changes. These are
the complete non-frontier sources of the selected warm image. -/
def inherited (side : Side) : Finset ℕ :=
  {239,240,241,224,105,120,123,152,153,154,155,
    (slots side.variant).base.val,(slots side.variant).cache.val}

theorem left_inherited :
    inherited .left = {239,240,241,224,105,120,123,152,153,154,155,219,233} := rfl
theorem right_inherited :
    inherited .right = {239,240,241,224,105,120,123,152,153,154,155,232,234} := rfl

theorem sources (side : Side) :
    (List.map Transfers.src (links side.variant)).toFinset = insert 212 (inherited side) := by
  cases side <;> decide

theorem recover {F : ℕ} (h : Scalars {c with F := F} s)
    (keep : ∀ i ∈ inherited side, v i = s i) (cursor : v 212 = (c.F : ℤ))
    (clean : Guest.Clean c.F v) : Descriptors side s v ∧ Scalars c v := by
  refine ⟨⟨keep _ ?_, keep _ ?_, keep _ ?_, keep _ ?_, keep _ ?_, keep _ ?_⟩,
    cursor, (keep _ ?_).trans h.count, (keep _ ?_).trans h.split,
    (keep _ ?_).trans h.exponent, (keep _ ?_).trans h.x, (keep _ ?_).trans h.y,
    (keep _ ?_).trans h.b, (keep _ ?_).trans h.q, h.positive, clean⟩
  all_goals simp [inherited]

/-- Recover the full rational and integer side and the rational Gram
identities through the returned registers, without a fresh rank premise. -/
theorem WarmExit.slices (h : WarmExit side p f b c B t w P u y) :
    let q := (y.mem (slots side.variant).base.val).toNat
    HotSetup.Side q B (side.query B t w) y.mem ∧
    HotSetup.Gram q (y.mem 188).toNat B (side.query B t w) y.mem ∧
    y.mem 163 = y.mem (scaleAt q m n) := by
  have high : 189 ≤ (slots side.variant).base.val := by cases side <;> decide
  have eq : (u.mem (slots side.variant).base.val).toNat = side.base f m n :=
    Nat.add_right_cancel (Int.natCast_inj.mp (h.locations.1.symm.trans h.header.matrix))
  rw [h.kept.unchanged _ high, eq, h.header.cache, Int.toNat_natCast]
  exact ⟨HotSetup.side h.bank.cleared, h.bank.gram,
    h.own.actual.trans h.bank.cleared.product.2.1.symm⟩

/-- All arithmetic, the indirect access, the canonical views and the
uniform time and space bounds refer to a single execution. -/
structure Handoff (side : Side) (p f b : ℕ) (c : Call) (B : Basis m n)
    (t : Fin m → ℚ) (w : Tape n) (P : Program) (u y : State) : Prop extends
    WarmExit side p f b c B t w P u y where
  load : LoadTrace P u y (scaleAt (side.base f m n) m n) (denominator B (side.query B t w))
  paid : Local P u y (warmPrice m n b c u.pc)
  resources : TapeRAM.PrefixSafe P u 24 (warmPrice m n b c u.pc) (writes side.variant)

theorem handoff (r : Ready true x p f b B t w z) (hp : p ≤ f)
    (old : Retained (finish f m n) z.mem u.mem) (desc : Descriptors side z.mem u.mem)
    (call : Scalars c u.mem) (live : u.halted = false)
    (site : Guest.Placed P u.pc (code side.variant u.pc)) :
    ∃ y, Handoff side p f b c B t w P u y := by
  obtain ⟨y, out, bill⟩ := warm_trace r hp old desc call live site
  obtain ⟨paid, safe⟩ := out.charged hp
  exact ⟨y, out, bill, paid, safe⟩

theorem after_allocations (r : Ready true x p f b B t w z) (hp : p ≤ f)
    (old : Retained (finish f m n) z.mem u.mem)
    (args : Scalars {c with F := finish f m n} z.mem)
    (keep : ∀ i ∈ inherited side, u.mem i = z.mem i)
    (cursor : u.mem 212 = (c.F : ℤ)) (clean : Guest.Clean c.F u.mem)
    (live : u.halted = false) (site : Guest.Placed P u.pc (code side.variant u.pc)) :
    ∃ y, Handoff side p f b c B t w P u y := by
  obtain ⟨desc, call⟩ := recover (c := c) args keep cursor clean
  exact handoff r hp old desc call live site

/-- At a real hot setup entry, p ≤ f follows from the existing wire
layout. Every supported draw allows both continuations at every later PC. -/
theorem cached (entry : Entry p f B t x.mem) (rank : LinearIndependent ℚ B.col)
    (live : x.halted = false) (here : Guest.Placed P x.pc (HotSetup.code x.pc)) :
    let b := (cvpBits B t).length
    ∃ μ, HotSetup.Execution true P x p f b B t μ ∧
      Stage P x (HotSetup.price true f m n b x.pc) (Draw.fairBits n) (Ready true x p f b B t) μ ∧
      ∀ e ∈ μ.support, ∀ (side : Side) (c : Call) (Q : Program) (u : State),
        Retained (finish f m n) e.state.mem u.mem → Descriptors side e.state.mem u.mem →
        Scalars c u.mem → u.halted = false → Guest.Placed Q u.pc (code side.variant u.pc) →
        ∃ y, Handoff side p f b c B t e.value Q u y := by
  obtain ⟨μ, setup, stage⟩ := HotSetup.cached_stage entry rank live here
  have hp : p ≤ f := (Nat.le_add_right ..).trans entry.room
  exact ⟨μ, setup, stage, fun e he _ _ _ _ => handoff (stage.post e he).1 hp⟩

#print axioms sources
#print axioms recover
#print axioms WarmExit.slices
#print axioms handoff
#print axioms after_allocations
#print axioms cached
end CVPRelease.ListHeaders
