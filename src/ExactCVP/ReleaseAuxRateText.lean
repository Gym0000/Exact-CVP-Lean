import ExactCVP.ReleaseAuxRatePrefix

/-! # Fixed deterministic text before the stochastic branch

The joint window is used only for the compositional judgment. The price
is the sum of the physical subcall prices in their own windows.
-/

namespace CVPRelease.AuxRate
open LinftySVP.Algorithm (Program State run run_add)
open LinftySVP.Algorithm.Structured (At fragment SameOutside fragment_seq)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open TabAllocate (common)

def transfer (xs : List Transfers.Link) := block (Transfers.ops xs)
def chartText : Text := .seq (transfer AuxChart.zero) AuxRows.text
def headerText : Text := .seq (transfer AuxPublish.headers) (transfer AuxPublish.index)
def publishText : Text := .seq headerText (.seq AuxFinish.initText (transfer AuxPublish.restore))
def prefixText : Text := .seq chartText publishText

theorem prefix_size : (lowered prefixText).size = 271 := rfl
theorem prefix_clean : coinFree (lowered prefixText) = true := rfl

theorem code_seq (x y : Text) (pc : ℕ) :
    ScheduleRAM.code (.seq x y) pc = ScheduleRAM.code x pc ++
      ScheduleRAM.code y (pc+(lowered x).size) := by
  unfold ScheduleRAM.code
  rw [show lowered (.seq x y) = .seq (lowered x) (lowered y) from rfl, fragment_seq]

theorem text_eq (pc : ℕ) :
    program pc = ScheduleRAM.code prefixText pc ++ AuxWalk.program (pc+271) := by
  rw [prefixText,code_seq,chartText,publishText,code_seq,code_seq,headerText,code_seq,code_seq]
  simp only [program,AuxChart.program,AuxPublish.program,List.append_assoc]
  rfl

def chartWrites (a : Frame) :=
  Transfers.touched AuxChart.zero ∪ AuxRows.writes 0 a.l a.k 1 a.f
def headerWrites := Transfers.touched AuxPublish.headers ∪ Transfers.touched AuxPublish.index
def publishWrites (f : ℕ) :=
  headerWrites ∪ (AuxFinish.initWrites f ∪ Transfers.touched AuxPublish.restore)
def writes (a : Frame) := chartWrites a ∪ publishWrites a.next

/-- Exact execution length and a separately priced instruction sum. -/
structure Path (T : Text) (P : Program) (s z : State) (E : Finset ℕ) (k C : ℕ) : Prop where
  exactRun : ∃ W, Edge.ExactRun W T s.mem z.mem k E
  run : run P k s = PMF.pure z
  bound : k ≤ C
  time : z.time ≤ s.time+C
  live : z.halted = false

variable {T U : Text} {P : Program} {s v z : State} {E F : Finset ℕ} {i j b c : ℕ}

theorem Path.join (h : Path T P s v E i b) (r : Path U P v z F j c) :
    Path (.seq T U) P s z (E ∪ F) (i+j) (b+c) := by
  obtain ⟨W,x⟩ := h.exactRun
  obtain ⟨V,y⟩ := r.exactRun
  have f := PeelRAM.widen (W := common W V) x (le_max_left ..) (le_max_left ..)
  have g := PeelRAM.widen (W := common W V) y (le_max_right ..) (le_max_right ..)
  exact ⟨⟨_,TabAllocate.ExactRun.join f g⟩,LayerJoin.follow h.run r.run,
    Nat.add_le_add h.bound r.bound,
    (r.time.trans (Nat.add_le_add_right h.time _)).trans_eq (Nat.add_assoc ..),r.live⟩

theorem Path.localRun (h : Path T P s z E i b) : FlagImage.Local P s z b :=
  ⟨⟨_,h.bound,h.run⟩,h.time,h.live⟩

theorem Path.library (h : Path T P s z E i b) (live : s.halted = false)
    (site : Guest.Placed P s.pc (ScheduleRAM.code T s.pc))
    (fixed : coinFree (lowered T) = true) :
    (∃ W, Runs W T s.mem i E (fun u => u = z.mem)) ∧
    PrefixIn T s.mem i E ∧ SameOutside E s.mem z.mem ∧
    WritePrefix P s i E ∧ DenomRAM.Billed P s z i ∧
    ∀ j ≤ i, ∀ u ∈ (LinftySVP.Algorithm.run P j s).support, SameOutside E s.mem u.mem := by
  obtain ⟨W,x⟩ := h.exactRun
  have wr := x.writes P s rfl live site
  exact ⟨⟨W,x.runs rfl⟩,x.writes,x.frame,wr,QueryRAM.billed x fixed live site h.run h.live,
    fun j hj u hu => wr.frame j hj u hu⟩

theorem movement {xs : List Transfers.Link}
    (r : ScheduleRAM.Return P (Transfers.ops xs) b (xs.length+1) E s z) :
    Path (transfer xs) P s z E (xs.length+1) (Transfers.price xs b) :=
  ⟨⟨_,r.checked.exactRun r.len⟩, r.run_eq,
    Nat.le_mul_of_pos_left _ (by omega : 0 < 28 + Nat.pow (b+12) 2),r.paid,r.live⟩

#print axioms prefixText
#print axioms text_eq
#print axioms Path.join
#print axioms Path.library

end CVPRelease.AuxRate
