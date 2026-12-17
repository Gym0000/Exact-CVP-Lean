import ExactCVP.ReleaseBatchSetupTrace

/-! Inspect the actual states at the three interfaces inside the setup. -/
namespace CVPRelease.BatchSetup

open LinftySVP.Algorithm (Memory State Program WellFormed run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis svpBits)
open MatVec (Mat)

variable {x free m r n w l b j t : ℕ} {e : ℤ} {X : Mat m r} {Q : Basis m r}
    {s u v : State} {H S : Program}

open LinftySVP.Algorithm.Structured (fragment fragment_length)
open LinftySVP.Layered.Main (lowered ctl)

/-- A split at each physical return. Only the encoder duration varies with the
input values once the rank is fixed. -/
structure Stages (H : Program) (s y z v u : State) (t j x free n : ℕ)
    (e : ℤ) (X : Mat m r) (Q : Basis m r) : Prop where
  count : t = prepareTicks r + (j + 12) + 13
  bounded : j ≤ QueryRAM.wireTicks m r (inputWidth e X)
  prepareLaw : run H (prepareTicks r) s = PMF.pure y
  first : y.pc = s.pc+33
  input : Issued.Entry x (a free m r n) (fields free m r n) (p free m r n) e 0 X 1 y.mem
  wireSite : At H y.pc (QueryRAM.wireCode y.pc)
  wireLaw : run H j y = PMF.pure z
  second : z.pc = s.pc+158
  encoded : QueryRAM.Encoded (fields free m r n) (p free m r n) (inputWidth e X) Q z.mem
  ports : Issued.Ports (p free m r n) (a free m r n) r (svpBits Q).length 0 z.mem
  prologueSite : At H z.pc (Issued.setup z.pc)
  prologueLaw : run H 12 z = PMF.pure v
  third : v.pc = s.pc+170
  descriptors : Issued.Descriptors (p free m r n) (a free m r n) r (svpBits Q).length 0 v.mem
  finishLaw : run H 13 v = PMF.pure u

theorem sites {pc : ℕ} (h : At H pc (program pc)) :
    At H pc (fragment ctl (lowered prepare) pc) ∧
    At H (pc+33) (QueryRAM.wireCode (pc+33)) ∧
    At H (pc+158) (Issued.setup (pc+158)) ∧
    At H (pc+170) (fragment ctl (lowered finish) (pc+170)) := by
  rw [image] at h
  have middle := h.left.right
  rw [fragment_length, prepare_size] at middle
  have pro := middle.right
  rw [Issued.wire_length] at pro
  have last := h.right
  rw [List.length_append, List.length_append, fragment_length, prepare_size,
    Issued.wire_length, Issued.setup_length] at last
  exact ⟨h.left.left, middle.left, pro, last⟩

theorem Run.stages (h : Run H s u t x free n w e X Q) :
    ∃ y z v j, Stages H s y z v u t j x free n e X Q := by
  let l := (svpBits Q).length
  let b := inputWidth e X
  have lay := h.entry.layout
  obtain ⟨m₁,prep,entry,reg,_⟩ := prepare_exact h.entry
    (show p free m r n ≤ (window free m r n b l).hi from (bank_ge ..).trans room)
  obtain ⟨y,mem₁,first⟩ := BatchSetup.passage prep.steps h.live
  subst m₁
  have wire := QueryRAM.wire_run (lay.query (w := inputWidth e X)) entry.input h.entry.rep
    (QueryRAM.inputBounds h.entry.pos X 1) le_rfl entry.dest lay.encoder
  rw [QueryRAM.identity_eq] at wire
  obtain ⟨m₂,j,steps,bound,encoded,frame,_⟩ := wire
  obtain ⟨z,mem₂,second⟩ := BatchSetup.passage steps first.live
  subst m₂
  have ports := lay.ports entry frame encoded.source.header h.entry.rank_length
  obtain ⟨m₃,pro,desc⟩ := Issued.prologue_exact ports
  obtain ⟨v,mem₃,third⟩ := BatchSetup.passage pro.steps second.live
  subst m₃
  have keep := wire_keeps h.entry.freeHigh (l := l) (frame.union_trans pro.frame)
  have regs : Registers x free m r n e v.mem := by
    constructor <;> rw [keep _ (by omega)]
    all_goals first | exact reg.rows | exact reg.cols | exact reg.base | exact reg.denom |
      exact reg.next | exact reg.original
  obtain ⟨m₄,post,_⟩ := finish_exact regs h.entry.freeHigh
    ((Nat.le_add_right ..).trans h.entry.below) (room (b := b)) desc
  obtain ⟨last,_,fourth⟩ := BatchSetup.passage post.steps third.live
  obtain ⟨count,eq⟩ := h.passage.unique ((first.seq (second.seq third)).seq fourth)
  subst last
  have pc₁ : y.pc = s.pc + 33 := first.pc
  have pc₂ : z.pc = s.pc + 158 := by rw [second.pc, QueryRAM.wire_size, pc₁]
  have pc₃ : v.pc = s.pc + 170 := by rw [third.pc, Issued.size, pc₂]
  obtain ⟨a₁,a₂,a₃,a₄⟩ := sites h.site
  rw [← pc₁] at a₂
  rw [← pc₂] at a₃
  rw [← pc₃] at a₄
  exact ⟨y,z,v,j,count,bound,first.law H a₁,pc₁,entry,a₂,second.law H a₂,pc₂,encoded,
    ports,a₃,third.law H a₃,pc₃,desc,fourth.law H a₄⟩

#print axioms sites
#print axioms Run.stages

end CVPRelease.BatchSetup
