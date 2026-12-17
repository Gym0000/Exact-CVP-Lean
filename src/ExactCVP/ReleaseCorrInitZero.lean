import ExactCVP.ReleaseCorrInitCaller

/-! # Optional zero start from an arbitrary old current buffer -/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Program State Memory run bits space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun RowAt Observed Log)
open Correction (count)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open CVP.FixedMoves (correct walk)
open CVP.ResidentFuel (result)
open CVP.ResidentRound (point)
open CVP.ResidentPack (coeffWidth)

variable {m n N src k : ℕ} {p : Config} {u : Memory} {P : Program} {s v z : State}
  {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c x : Fin n → ℤ} {us : List (Fin n → ℤ)}

variable {W : Window} {text : Text} {E : Finset ℕ} {log : Log} {j : ℕ}

/-- No data premise on the current row. -/
structure Raw (p : Config) (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (us : List (Fin n → ℤ)) (u : Memory) : Prop where
  ports : Ports p m n us.length u
  space : Space p m n (count us)
  matrix : ∀ i j, u (p.matrixBase+i.val*n+j.val) =
    CVPBase.Distance.clear (CVPBase.Distance.denominator B t) (B i j)
  target : ∀ i, u (p.targetBase+i.val) =
    CVPBase.Distance.clear (CVPBase.Distance.denominator B t) (t i)
  moves : ∀ i x, us[i]? = some x → RowAt u (p.moveBase+i*n) x

theorem Entry.raw (h : Entry p B t c us u) : Raw p B t us u :=
  ⟨h.ports, h.space, h.data.matrix, h.data.target, h.data.moves⟩

theorem Raw.entry (h : Raw p B t us u) :
    Entry p B t (point n (p.cp (count us) n) u) us u :=
  ⟨h.ports, h.space, h.matrix, h.target, fun _ => rfl, h.moves⟩

/-- Initialize from the existing physical point, regardless of its value. -/
theorem init_raw (h : Raw p B t us u) :
    Runs (p.window m) initText u (initTicks n) (initWrites p (count us) n)
      (Installed p B t (point n (p.cp (count us) n) u) us) := init_run h.entry

def clearOps : Ops :=
  [.const ⟨8, by decide⟩ 1,
   .mul ⟨9, by decide⟩ ⟨19, by decide⟩ ⟨8, by decide⟩,
   .mul ⟨10, by decide⟩ ⟨24, by decide⟩ ⟨8, by decide⟩,
   .const ⟨11, by decide⟩ 0]

def clearText : Text := .seq (block clearOps) (rowLoop false)

/-- An alternative fixed entry that also zeros all current coordinates. -/
def zeroText : Text := .seq initText clearText
def zeroProgram := program zeroText
def zeroTicks (n : ℕ) := initTicks n + replaceTicks n
def zeroWrites (p : Config) (N n : ℕ) := initWrites p N n ∪ rowWrites (p.cp N n) n
def zeroLog (p : Config) (m n N : ℕ) :=
  initLog p m n N ++ transferLog false 0 (p.cp N n) (0 : Fin n → ℤ)

theorem zero_clean : RSA.Machine.Primitives.coinFree (lowered zeroText) = true := rfl
theorem zero_size : (lowered zeroText).size = 58 := rfl
theorem zero_length (pc : ℕ) : (zeroProgram pc).length = 58 := rfl
theorem zero_ticks (n : ℕ) : zeroTicks n = 16*n+101 := by
  rw [zeroTicks, (ticks n).1, (ticks n).2]
  omega

theorem clear_exact (h : Installed p B t c us u) :
    let dst := p.cp (count us) n
    (∃ v, ExactRun (p.window m) clearText u v (replaceTicks n) (rowWrites dst n) ∧
      Installed p B t 0 us v) ∧ Observed clearText u (transferLog false 0 dst (0 : Fin n → ℤ)) := by
  intro dst
  let W := p.window m
  have b := h.space.bounds
  have lo : 256 < dst := by unfold dst; omega
  have hi : dst+n ≤ W.hi := b.2.2.1.trans ((Nat.le_add_right _ n).trans
    (b.2.2.2.le.trans h.space.limit.2.1))
  have r : Region W false 0 dst n := ⟨lo, hi, by omega, by simp⟩
  have dim : LinftySVP.Algorithm.addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have dest : LinftySVP.Algorithm.addressBits dst ≤ (W.env 0).width :=
    address_word (i := dst) (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have cols := h.ready.input.source.header.cols
  have ptr : u 24 = ↑dst := h.ready.input.source.pointAddr
  have safe : safeBlock W clearOps u := by
    simp [clearOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, cols, ptr]
    omega
  have writes : writesIn scratch clearOps u := by
    simp [clearOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.writeAddress, mem_scratch]
  have cur : Cursors 0 dst n (evalBlock clearOps u) := by
    constructor <;> simp [clearOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.eval,
      Finsupp.update_apply, cols, ptr]
  obtain ⟨⟨v, path, row⟩, log⟩ := transfer_exact (x := (0 : Fin n → ℤ)) r
    (ExactRun.ofBlock _ safe writes) cur
    (Observed.ops _ (by simp [clearOps, LinftySVP.Algorithm.Structured.Named.Op.lower]) rfl) (fun _ => rfl) (fun _ => zero)
  exact ⟨⟨v, path, h.update path.frame row⟩, log⟩

theorem zero_exact (h : Raw p B t us u) :
    (∃ z, ExactRun (p.window m) zeroText u z (zeroTicks n) (zeroWrites p (count us) n) ∧
      Installed p B t 0 us z) ∧ Observed zeroText u (zeroLog p m n (count us)) := by
  obtain ⟨⟨_, init, post⟩, first⟩ := init_exact h.entry
  obtain ⟨⟨z, path, out⟩, last⟩ := clear_exact post
  exact ⟨⟨z, (init.enlarge Finset.subset_union_left).seq
    (path.enlarge Finset.subset_union_right), out⟩, first.seq init (initLog_length ..) last⟩

theorem zero_run (h : Raw p B t us u) :
    Runs (p.window m) zeroText u (zeroTicks n) (zeroWrites p (count us) n) (Installed p B t 0 us) := by
  obtain ⟨_, path, post⟩ := (zero_exact h).1
  exact path.runs post

abbrev Zeroed (p : Config) (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (us : List (Fin n → ℤ)) :=
  Placed (p.window m) zeroText (zeroTicks n) (zeroWrites p (count us) n)
    (zeroLog p m n (count us)) (Installed p B t 0 us)

theorem zero_placed (h : Raw p B t us s.mem) (live : s.halted = false)
    (place : At P s.pc (zeroProgram s.pc)) : ∃ z, Zeroed p B t us P s z := by
  obtain ⟨⟨_, path, post⟩, log⟩ := zero_exact h
  have len : (zeroLog p m n (count us)).length = zeroTicks n := by
    rw [zeroLog, List.length_append, initLog_length, transferLog_length, zeroTicks]
  obtain ⟨z, _, hosts⟩ := place_exact (post := Installed p B t 0 us) path post log len
    (by rw [zero_ticks]; omega) (fun _ => ⟨0, rfl⟩) s rfl live
  exact ⟨z, hosts P place⟩

theorem zero_time (r : Zeroed p B t us P s z) :
    z.time ≤ s.time + fee (initBits p m s.pc + 6) 0 (16*n+101) := by
  refine r.time.trans (Nat.add_le_add_left ?_ _)
  rw [zero_ticks]
  exact setup_charge p m s.pc _ (by rw [zero_size]; decide)

#print axioms zeroText
#print axioms zeroProgram
#print axioms init_raw
#print axioms zero_run
#print axioms zero_placed
#print axioms zero_time

end CVPRelease.CorrInit
