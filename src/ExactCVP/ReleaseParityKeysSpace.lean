import ExactCVP.ReleaseParityKeysClean

/-!
# Peak space with arbitrary background memory

Bounds on effective addresses alone do not bound transferred values.
For the packer we use its full access trace. For the winner we use the
operand certificate carried by its execution. We charge each changed
cell once at any prefix, independent of the size of the old word.
-/

namespace CVPRelease.ParityKeys

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open Edge (RowAt TableAt Fits FitsTable ExactRun Log loopLog loopLog_length Observed)
open ScoreRAM (Traced)
open WinnerRAM (Bases)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

open LinftySVP.Algorithm renaming Instr → Ins, step → cpuStep, space → ramSpace
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open Chunks (Access Follows indirect)

variable {W : Window} {B : Bases} {n p u w H L k : ℕ} {m v : Mem}
  {xs : List (Spec.Coeff n)} {score : Fin xs.length → ℤ}
  {P : Prog} {s z : CPU}

/-- The value actually transferred at an indirect access fits w bits. -/
def TransferFits (w : ℕ) : Option Access → Prop
  | none => True
  | some (.read _ a) | some (.write _ a) => bitCount a ≤ w

theorem log_fits {out : ℕ} (hx : FitsTable w xs.get) (wide : n ≤ w) :
    ∀ a ∈ packLog p out xs, TransferFits w a := by
  have no : TransferFits w none := trivial
  rw [packLog, List.forall_mem_append]
  refine ⟨by simp [no], Edge.loopLog_all no ?_ _ _⟩
  intro i
  rw [bodyLog, List.forall_mem_append, List.forall_mem_append, rowLog, List.forall_mem_append]
  have put : TransferFits w (some (.write (out+i.val) (key (xs.get i)))) :=
    (key_bits _).trans wide
  refine ⟨by simp [no], ⟨by simp [no], Edge.loopLog_all no ?_ _ _⟩, by simp [no]; exact put⟩
  intro j
  have get : TransferFits w (some (.read (p+i.val*n+j.val) (xs.get i j))) := hx i j
  simp [digitLog, no]
  exact get

def Transfers (w : ℕ) (m : Mem) (op : Ins) := TransferFits w (indirect m (some op))

theorem pack_transfers {out : ℕ} (trace : Follows P s (packLog p out xs))
    (hx : FitsTable w xs.get) (wide : n ≤ w) :
    AtSteps P (packTicks xs.length n) s (Transfers w) := by
  intro j hj y hy _ op fetch
  have lt : j < (packLog p out xs).length := by rwa [packLog_length]
  unfold Transfers
  rw [← fetch, trace j lt y hy]
  exact log_fits hx wide _ (List.getElem_mem lt)

theorem winner_transfers (meter : AtSteps P k s (WinnerRAM.Priced W L)) :
    AtSteps P k s (Transfers (W.env L).width) := by
  intro j hj y hy live op fetch
  have h := (meter j hj y hy live op fetch).2.2
  have wide : WinnerRAM.operandWidth W ≤ (W.env L).width := width_mono W L
  cases op <;> simp [Transfers, TransferFits, indirect, operands] at h ⊢ <;> omega

/-- A bound on changed cells only. In particular it does not constrain
the entry values of temporaries, output slots, or any dictionary. -/
def Small (w : ℕ) (m v : Mem) := ∀ a, v a = m a ∨ bitCount (v a) ≤ 2*w+1

theorem small_update (m : Mem) (a : ℕ) {x : ℤ} (h : bitCount x ≤ 2*w+1) :
    Small w m (m.update a x) := by
  intro j
  by_cases eq : j = a
  · subst j
    exact .inr (by simpa)
  · exact .inl (by simp [Finsupp.update_apply, eq])

theorem exec_small {op : Ins} (pc : ℕ) (h : InstructionBounds H w m op) (io : Transfers w m op) :
    Small w m (op.exec pc m).2 := by
  cases op <;> simp only [InstructionBounds, FasterSVP.RAM.Instr.exec, Transfers, indirect,
    TransferFits] at h io ⊢
  · exact small_update _ _ (by omega)
  · exact small_update _ _ ((bits_add_bound _ _ h.2.2.2.1 h.2.2.2.2).trans (by omega))
  · exact small_update _ _ ((bits_sub_bound _ _ h.2.2.2.1 h.2.2.2.2).trans (by omega))
  · exact small_update _ _ ((bits_mul_bound ..).trans (by omega))
  · apply small_update
    exact (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans
      (h.2.2.2.1.trans (by omega))
  · exact small_update _ _ ((bits_emod_bound ..).trans (by omega))
  · exact small_update _ _ (by omega)
  · exact small_update _ _ (by omega)
  all_goals exact fun _ => .inl rfl

theorem step_small (ok : s.halted = false → ∀ op, P[s.pc]? = some op →
    InstructionBounds H w s.mem op ∧ Transfers w s.mem op)
    (hz : z ∈ (cpuStep P s).support) : Small w s.mem z.mem := by
  unfold cpuStep FasterSVP.RAM.step at hz
  split at hz
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    exact fun _ => .inl rfl
  · rename_i live
    split at hz
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      exact fun _ => .inl rfl
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      exact fun _ => .inl rfl
    · obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      apply small_update
      have h : bitCount (if b then (1 : ℤ) else 0) ≤ 1 := by cases b <;> decide
      exact h.trans (by omega)
    · rename_i op _ _ fetch
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      obtain ⟨bound, io⟩ := ok (Bool.eq_false_iff.mpr live) op fetch
      exact exec_small s.pc bound io

theorem prefix_small {j : ℕ} (bounds : LinkedBounds.PrefixBounds P s k H w)
    (io : AtSteps P k s (Transfers w)) (hj : j ≤ k) (hz : z ∈ (execute P j s).support) :
    Small w s.mem z.mem := by
  induction j generalizing z with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    exact fun _ => .inl rfl
  | succ j ih =>
    rw [LinftySVP.Algorithm.run_add] at hz
    obtain ⟨y, hy, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    rw [LinftySVP.Algorithm.run_one] at hz
    have prev := ih (by omega) hy
    have next : Small w y.mem z.mem := step_small (H := H)
      (fun live op fetch => ⟨bounds j hj y hy live op fetch, io j hj y hy live op fetch⟩) hz
    intro a
    rcases next a with eq | fit
    · rw [eq]
      exact prev a
    · exact .inr fit

def extraSpace (W : Window) (L u : ℕ) :=
  (23+5*u) * (addrBits W.hi + 2*(W.env L).width + 2)

theorem capacity_bound (lay : Layout W p B u n) {a : ℕ} (ha : a ∈ capacity B u n) : a < W.hi := by
  rcases Finset.mem_union.mp ha with pack | win
  · have := lay.win.keys.room
    have := lay.win.keys.bound
    rw [mem_packWrites] at pack
    omega
  · exact lay.win.capacity_bound win

theorem space_bound (lay : Layout W p B xs.length n) (hs : Fits W.width score)
    (fr : SameOutside (writes B xs score) m v) (small : Small (W.env L).width m v) :
    ramSpace v ≤ ramSpace m + extraSpace W L xs.length := by
  let U := { W with width := 2*(W.env L).width - (addrBits W.hi + 2) }
  have eq : WinnerRAM.tempWidth U = 2*(W.env L).width + 1 := by
    rw [WinnerRAM.tempWidth, WinnerRAM.operandWidth_eq]
    have mono := width_mono W L
    simp only [Window.env, Nat.max_zero] at mono ⊢
    simp only [U, Window.env]
    omega
  have temp : WinnerRAM.Temporaries U m v := by
    unfold WinnerRAM.Temporaries
    rw [eq]
    exact small
  have h := WinnerRAM.space_bound (W := U)
    (fun _ ha => capacity_bound lay (writes_sub hs ha)) fr temp
  rw [eq, show U.hi = W.hi from rfl, show addrBits W.hi + (2*(W.env L).width + 1) + 1 =
    addrBits W.hi + 2*(W.env L).width + 2 by omega] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (writes_card ..)) _)

#print axioms pack_transfers
#print axioms winner_transfers
#print axioms small_update
#print axioms exec_small
#print axioms step_small
#print axioms capacity_bound
#print axioms log_fits
#print axioms prefix_small
#print axioms space_bound

end CVPRelease.ParityKeys
