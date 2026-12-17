import ExactCVP.ReleaseShearRAMPlacement

/-! # Public resource guarantees on a single placed execution -/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm (Instr init deterministicState bits_add_bound bits_sub_bound
  bits_mul_bound bits_emod_bound)
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (PriceTrace relocate Aligned)
open CenterRAM (image consumed)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
variable {W : Window} {t : Text} {s z : State} {k n w a h dst len budget : ℕ}
  {post keep : Memory → Prop} {p : Pointers} {x : Row n}

theorem footprint_card (h dst len : ℕ) :
    (footprint h dst len).card ≤ (h-20+1)+len := by
  unfold footprint bankSet
  refine (Finset.card_union_le ..).trans (Nat.add_le_add ((Finset.card_union_le ..).trans ?_) ?_)
  · simp
  · simp [rg]

theorem footprint_inside (small : h ≤ 100) (room : 256 < W.hi) (top : dst+len ≤ W.hi)
    (i : ℕ) (mem : i ∈ footprint h dst len) : i < W.hi := by
  rw [mem_footprint] at mem
  omega

/-- In addition to the exact instruction-price trace, charge and prefix
frames in Charged, this gives changed-word and sparse-space estimates for
every prefix. The peak estimate is independent of the original peak and
code size except for retaining any larger initial peak. -/
structure Execution (W : Window) (t : Text) (s : State) (budget : ℕ)
    (E : Finset ℕ) (cells : ℕ) (post keep : Memory → Prop) (z : State) (k : ℕ) : Prop
    extends WeighAll.Charged W t s budget E post keep z k where
  localBounds : ∀ P, At P s.pc (fragment ctl (lowered t) s.pc) →
    DataBound W P s k ∧ z.time ≤ s.time + W.unit (s.pc+(lowered t).size) * budget ∧
    z.peak ≤ max s.peak (space s.mem + extra W cells) ∧
    ∀ j ≤ k, ∀ u ∈ (run P j s).support, space u.mem ≤ space s.mem + extra W cells

theorem execution_of_charged
    (c : WeighAll.Charged W t s budget (footprint h dst len) post keep z k)
    (clean : coinFree (lowered t) = true) (first : 0 < a)
    (check : flow a (lowered t).size 0 (image t) = true)
    (small : h ≤ 100) (size : (lowered t).size ≤ 256)
    (room : 256 < W.hi) (top : dst+len ≤ W.hi) (live : s.halted = false) :
    Execution W t s budget (footprint h dst len) (h-20+1+len) post keep z k := by
  refine ⟨c,fun P code => ?_⟩
  obtain ⟨_,wr,_,⟨q,op,tr,_⟩,_,cost⟩ := c.placed P code
  have data := data_bound clean (size.trans room.le) first check c.steps live code tr
  exact ⟨data,(cost _ le_rfl).2.1,peak tr data wr
    (footprint_inside small room top) (footprint_card ..)⟩

theorem execution (b : Bounds W p x w) (d : Input p x s.mem) (live : s.halted = false) :
    ∃ z k, Execution W text s (ticks n w) (writes p.dst n) (57 + rowLen n)
      (fun u => WordsAt u p.dst x.words)
      (fun u => Input p x u ∧ WeighAll.HighFrame s.mem (rg p.dst (rowLen n)) u) z k := by
  obtain ⟨z,k,c⟩ := placed b d live
  exact ⟨z,k,execution_of_charged c clean (by decide : 0 < 20) text_flow
    (by decide) (by rw [text_size]; decide) b.layout.room b.layout.top live⟩

theorem batch_execution {C : LevelReuse.Cache n} {T : ZM n n} {hk : k ≤ n}
    (b : BatchLayout W p n k) (wide : width n w ≤ W.width)
    (fits : ∀ i, Fits (atRow C T hk i) w) (d : BatchInput p C T hk s.mem)
    (live : s.halted = false) :
    ∃ z l, Execution W batchText s (batchTicks n w k) (batchWrites p.dst n k)
      (65 + k*rowLen n) (fun u => WordsAt u p.dst (tableWords C T hk))
      (fun u => BatchInput p C T hk u ∧ WeighAll.HighFrame s.mem (rg p.dst (k*rowLen n)) u)
      z l := by
  obtain ⟨z,l,c⟩ := batch_placed b wide fits d live
  exact ⟨z,l,execution_of_charged c batch_clean (by decide : 0 < 28) batch_flow
    (by decide) (by rw [batch_size]; decide) b.room b.top live⟩

/-- The last used address plus one. The single row is the case k = 1. -/
def limit (p : Pointers) (n k : ℕ) :=
  max (max (p.line+k*n) (p.target+k)) (max (p.matrix+n*n) (p.dst+k*rowLen n))

def window (p : Pointers) (n w k : ℕ) : Window :=
  ⟨258,limit p n k,width n w,by decide⟩

/-- Addresses and separations only. The three sources may overlap if the
resident words agree. No buffer besides the output is needed. -/
structure Separated (p : Pointers) (n k : ℕ) : Prop where
  line : 257 < p.line
  target : 257 < p.target
  matrix : 257 < p.matrix
  dst : 257 < p.dst
  lines : apart p.line (k*n) p.dst (k*rowLen n)
  targets : apart p.target k p.dst (k*rowLen n)
  shear : apart p.matrix (n*n) p.dst (k*rowLen n)

theorem Separated.batch (h : Separated p n k) (w : ℕ) :
    BatchLayout (window p n w k) p n k :=
  ⟨⟨h.line,(le_max_left ..).trans (le_max_left ..),h.lines⟩,
    ⟨h.target,(le_max_right ..).trans (le_max_left ..),h.targets⟩,
    ⟨h.matrix,(le_max_left ..).trans (le_max_right ..),h.shear⟩,
    h.dst,(le_max_right ..).trans (le_max_right ..)⟩

theorem Separated.single (h : Separated p n 1) (w : ℕ) :
    Layout (window p n w 1) n p := by
  obtain ⟨lines,targets,mat,hi,top⟩ := h.batch w
  simp only [one_mul] at lines targets mat top
  exact ⟨lines,targets,mat,hi,top⟩

/-- A closed polynomial for the real charge per instruction, where A
includes both the highest data address and the placed code end. -/
def unitCost (n w A : ℕ) := 1 + 3*A + Nat.pow (w+w+n+1+A+3) 2

theorem unit_eq (p : Pointers) (n w k L : ℕ) :
    (window p n w k).unit L = unitCost n w (addressBits (max (limit p n k) L)) := rfl

theorem word_eq (p : Pointers) (n w k : ℕ) :
    ((window p n w k).env 0).width = w+w+n+1+addressBits (limit p n k)+2 := by
  simp only [window, Window.env, width, Nat.max_zero]

theorem extra_eq (p : Pointers) (n w k cells : ℕ) :
    extra (window p n w k) cells = cells *
      (4*w+2*n+3*addressBits (limit p n k)+8) := by
  rw [extra,word_eq]
  change cells * (addressBits (limit p n k) + _ + 1) = _
  ring

#print axioms window
#print axioms unitCost
#print axioms execution
#print axioms batch_execution
end CVPRelease.ShearRAM
