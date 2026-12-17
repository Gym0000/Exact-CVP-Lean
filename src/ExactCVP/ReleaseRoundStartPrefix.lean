import ExactCVP.ReleaseRoundStartHandoff

/-! # The table stays readable throughout cache construction -/
namespace CVPRelease.RoundStart

open LinftySVP.Algorithm (Memory State Program run WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Schedule Cost Fits HasRate)
open Greedy (Tapes replay)

open TrialTable (coldPairs hotPairs copies total)
open TurnTable (requests read encode)
open GridSwitch (next)
variable {m n p q f : ℕ} {B A : Basis m n} {t : Fin m → ℚ} {s a b z : State}
    {P : Program} {c : Schedule} {x : Tapes n} {us : List (Coeff n)}
variable {X Y l h N d : ℕ} {u v : Memory}

/-- The specific ports and data words that are stable at every tick,
even while the cache temporarily owns part of the header. -/
structure TableFrame (f : ℕ) (u v : Memory) : Prop where
  low : ∀ i, 115 ≤ i → i ≤ 151 → v i = u i
  high : ∀ i, 258 ≤ i → i < f → v i = u i

theorem table_frame (fr : SameOutside (writes f m n) u v) (hf : 265 ≤ f) :
    TableFrame f u v := by
  constructor <;> intro i lo hi <;> apply fr <;>
    simp only [writes,Finset.mem_union,ColdCache.mem_writes,touched,Finset.mem_insert,
      Finset.mem_singleton] <;> omega

theorem TableFrame.words {xs : List ℤ} (fr : TableFrame f u v)
    (low : 258 ≤ d) (hi : d + xs.length ≤ f) (data : WordsAt u d xs) :
    WordsAt v d xs :=
  fun i => (fr.high _ (by omega) (by omega)).trans (data i)

/-- The live base and count determine the same ordered stream. -/
theorem TableFrame.transfer (fr : TableFrame f u v)
    (old : TurnTable.Result X l Y h N d u) (lo : 258 ≤ d) (ptr : u 212 = (f:ℤ)) :
    TurnTable.Inputs X l Y h N v ∧ v 150 = (d:ℤ) ∧ v 151 = (TurnTable.count l h N:ℤ) ∧
    WordsAt v d (encode (requests X l Y h N)) ∧ read v = requests X l Y h N := by
  have stop := Int.natCast_inj.mp (old.next.symm.trans ptr)
  have data := fr.words lo (xs := encode (requests X l Y h N))
    (by rw [TurnTable.encode_length,TurnTable.requests_length,stop]) old.table
  have base := (fr.low _ (by decide) (by decide)).trans old.base
  have num := (fr.low _ (by decide) (by decide)).trans old.length
  refine ⟨?_,base,num,data,?_⟩
  · have args := old.args
    cases args
    constructor <;> apply Eq.trans (fr.low _ (by decide) (by decide)) <;> assumption
  · rw [TurnTable.read,base,num,Int.toNat_natCast,Int.toNat_natCast]
    apply List.ext_getElem
    · rw [List.length_map,List.length_range,TurnTable.requests_length]
    · intro i _ hi
      rw [List.getElem_map,List.getElem_range]
      exact TurnTable.read_at data hi

theorem Stages.during {i : ℕ} {y : State} (e : Stages P s a b z p q f B t)
    (hi : i ≤ ticks m n) (hy : y ∈ (run P i s).support) :
    TableFrame f s.mem y.mem ∧ Guest.Clean (ColdCache.finish f m n) y.mem := by
  have fr := (e.charged.caller i hi y hy).2
  have hf := e.input.high
  refine ⟨table_frame fr hf,?_⟩
  intro j hj
  have endAt := ColdCache.finish_eq f m n
  exact (fr _ (by simp only [writes,Finset.mem_union,ColdCache.mem_writes,touched,
    Finset.mem_insert,Finset.mem_singleton]; omega)).trans (e.input.clean _ (by omega))

theorem Transition.table_at {i : ℕ} {y : State} (e : Transition P c A t x us s z)
    (hi : i ≤ ticks m n) (hy : y ∈ (run P i s).support) :
    let B := (replay A x n).basis
    let X := (s.mem 131).toNat
    TrialTable.Arrays B c X y.mem ∧
    WordsAt y.mem (next B c X) (encode (script B c X)) ∧
    read y.mem = read s.mem ∧ Guest.Clean (z.mem 212).toNat y.mem := by
  intro B X
  obtain ⟨a,b,path⟩ := e.physical
  obtain ⟨fr,clean⟩ := path.during hi hy
  have arr := e.input.image.arrays
  have tab := e.input.image.out
  obtain ⟨args,_,_,data,eq⟩ := fr.transfer tab arr.frontier path.input.cursor
  have free : next B c X ≤ (s.mem 212).toNat := by
    rw [tab.next,Int.toNat_natCast]
    exact Nat.le_add_right ..
  have lo : 258 ≤ X := arr.high
  obtain ⟨left,right⟩ := TrialTable.layout B c X
  refine ⟨⟨lo,args,fr.words lo ?_ arr.coldWords,fr.words ?_ ?_ arr.hotWords⟩,
    data,eq.trans tab.read_eq.symm,by rw [e.output.cursor,Int.toNat_natCast]; exact clean⟩
  · rw [GridRAM.pack_length]
    omega
  · omega
  · rw [GridRAM.pack_length]
    exact right.le.trans free

/-- Each new chart cell is the result of an indirect store in this very
run, before the link and transfer blocks. -/
theorem Stages.stores (e : Stages P s a b z p q f B t) :
    CacheRAM.Stores P s (ticks m n) (ColdCache.chart f m n) n z.mem := by
  intro i hi
  obtain ⟨j,hj,store⟩ := e.cache.stores i hi
  have lo := (mem_rg.mp hi).1
  have hf := e.input.high
  have hp : f ≤ ColdCache.residual f m n := Nat.le_add_right ..
  have ha : ColdCache.residual f m n ≤ ColdCache.chart f m n := Nat.le_add_right ..
  refine ⟨j,by unfold ticks; omega,?_⟩
  rw [e.copy.frame i (by rw [touched]; simp; omega),e.root.frame i (by simp; omega)]
  exact store

#print axioms table_frame
#print axioms TableFrame.transfer
#print axioms Stages.during
#print axioms Transition.table_at
#print axioms Stages.stores
end CVPRelease.RoundStart
