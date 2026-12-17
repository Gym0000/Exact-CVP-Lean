import ExactCVP.ReleaseMoveInitText

/-! # Exact execution of the prologue with no indirect loads -/

namespace CVPRelease.MoveInit

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {m : Memory} {p n H : ℕ} {W : Window}

/-- All bounds for the register arithmetic follow from the single final address. -/
private theorem room (hp : 258 ≤ p) (top : next p n H ≤ W.hi) :
    256 < W.hi ∧ H+17 ≤ W.hi ∧ n ≤ W.hi ∧ NetTape.length n H ≤ W.hi := by
  unfold next q r at top
  have := length_formula n H
  omega

theorem count_path (hp : 258 ≤ p) (top : next p n H ≤ W.hi) (e : Entry m p n H) :
    ∃ u, Ticket.Path W writes count m u (2+(1+(7*H.size+3))) [] ∧
      u 21 = (H.size : ℤ) := by
  obtain ⟨lo,hi,_⟩ := room hp top
  have wh : addressBits H ≤ (W.env 0).width := address_word (by omega)
  have safe : safeBlock W NetFront.seed m := by
    simp [NetFront.seed, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, e.height, show bits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn writes NetFront.seed m := by
    simp [NetFront.seed, writesIn, Named.Op.lower, writeAddress]
  have init : evalBlock NetFront.seed m 20 = (H : ℤ) := by
    simp [NetFront.seed, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, e.height]
  obtain ⟨u,g,len⟩ := PickTicket.size_path lo wh init
  exact ⟨u, (Ticket.Path.block _ safe wr).seq
    (Lookup.widenPath g (by decide : Setup.loopWrites ⊆ writes)), len⟩

private structure Reserved (n H : ℕ) (m : Memory) : Prop where
  bin : m 21 = (H.size : ℤ)
  stride : m 22 = ((H+17 : ℕ) : ℤ)
  amount : m 23 = ((n*(H+17) : ℕ) : ℤ)

private theorem reserve_path (hp : 258 ≤ p) (top : next p n H ≤ W.hi)
    (e : Entry m p n H) (bin : m 21 = (H.size : ℤ)) :
    ∃ u, Ticket.Path W writes (block reserve) m u 3 [] ∧ Reserved n H u := by
  obtain ⟨lo,hi,hn,_⟩ := room hp top
  have wh : addressBits H ≤ (W.env 0).width := address_word (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word hn
  have lit : bits (17 : ℤ) ≤ (W.env 0).width := address_word (i := 17) (by omega)
  have stride : bits ((H : ℤ)+17) ≤ (W.env 0).width := by
    simpa using address_word hi
  have safe : safeBlock W reserve m := by
    simp [reserve, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, e.height, e.rank, lit, stride]
    omega
  have wr : writesIn writes reserve m := by
    simp [reserve, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, Ticket.Path.block _ safe wr, ?_⟩
  constructor <;> simp [reserve, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    e.height, e.rank, bin]

private theorem measure_path (hp : 258 ≤ p) (top : next p n H ≤ W.hi)
    (e : Entry m p n H) (v : Reserved n H m) :
    ∃ u, Ticket.Path W writes (block measure) m u 4 [] ∧ Reserved n H u ∧
      u 201 = (NetTape.length n H : ℤ) := by
  obtain ⟨lo,hi,_,hl⟩ := room hp top
  rw [length_formula] at hl
  have wh : addressBits H ≤ (W.env 0).width := address_word (by omega)
  have wb : addressBits H.size ≤ (W.env 0).width := address_word (i := H.size) (by omega)
  have w₁ := address_word (w := W) (i := H.size + H.size) (by omega)
  have w₂ := address_word (w := W) (i := H.size + H.size + H) (by omega)
  have w₃ := address_word (w := W) (i := H.size + H.size + H + (H+17)) (by omega)
  have w₄ := address_word (w := W) (i := n*(H+17)) (by omega)
  have w₅ := address_word hi
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at w₁ w₂ w₃ w₄ w₅
  have safe : safeBlock W measure m := by
    simp [measure, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, e.height, v.bin, v.stride, v.amount]
    omega
  have wr : writesIn writes measure m := by
    simp [measure, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, Ticket.Path.block _ safe wr, ⟨?_,?_,?_⟩, ?_⟩
  all_goals simp [measure, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    e.height, v.bin, v.stride, v.amount, length_formula]

private theorem publish_path (hp : 258 ≤ p) (top : next p n H ≤ W.hi)
    (e : Entry m p n H) (v : Reserved n H m) (len : m 201 = (NetTape.length n H : ℤ)) :
    ∃ u, Ticket.Path W writes (block publish) m u 6 [] ∧ Ready p n H u := by
  obtain ⟨lo,_,hn,hl⟩ := room hp top
  unfold next q r at top
  have wn : addressBits n ≤ (W.env 0).width := address_word hn
  have wl : addressBits (NetTape.length n H) ≤ (W.env 0).width := address_word hl
  have wp : addressBits p ≤ (W.env 0).width := address_word (by omega)
  have wr := address_word (w := W) (i := p + NetTape.length n H) (by omega)
  have wq := address_word (w := W) (i := p + NetTape.length n H + n) (by omega)
  have ws := address_word (w := W) (i := n*n) (by omega)
  simp only [Nat.cast_add, Nat.cast_mul] at wr wq ws
  have safe : safeBlock W publish m := by
    simp [publish, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, e.rank, e.base, len,
      show bits (0 : ℤ) = 0 from rfl]
    omega
  have touched : writesIn writes publish m := by
    simp [publish, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, Ticket.Path.block _ safe touched, ⟨⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩⟩
  all_goals simp [publish, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    e.rank, e.height, e.base, v.bin, v.stride, v.amount, len, next, q, r,
    NetFront.size_eq, Residue.budget]

/-- Exact paid path. The counter takes seven ticks per positive quotient,
including the back edge, and there are nineteen other ticks. -/
theorem path (hp : 258 ≤ p) (top : next p n H ≤ W.hi) (e : Entry m p n H) :
    ∃ u, Ticket.Path W writes text m u (ticks H) [] ∧ Ready p n H u := by
  obtain ⟨a,f,bin⟩ := count_path hp top e
  have ea := e.keep f.frame
  obtain ⟨b,g,v⟩ := reserve_path hp top ea bin
  have eb := ea.keep g.frame
  obtain ⟨c,h,v',len⟩ := measure_path hp top eb v
  obtain ⟨u,j,ready⟩ := publish_path hp top (eb.keep h.frame) v' len
  rw [show ticks H = 2+(1+(7*H.size+3))+(3+(4+6)) by unfold ticks; omega]
  exact ⟨u, f.seq (g.seq (h.seq j)), ready⟩

theorem runs_in (hp : 258 ≤ p) (top : next p n H ≤ W.hi) (e : Entry m p n H) :
    Runs W text m (ticks H) writes (Ready p n H) := by
  obtain ⟨_,f,out⟩ := path hp top e
  exact f.runs le_rfl out

theorem runs (hp : 258 ≤ p) (e : Entry m p n H) :
    Runs (initWindow p n H) text m (ticks H) writes (Ready p n H) :=
  runs_in hp le_rfl e

theorem prefixIn (hp : 258 ≤ p) (e : Entry m p n H) : PrefixIn text m (ticks H) writes := by
  obtain ⟨_,f,_⟩ := path (W := initWindow p n H) hp le_rfl e
  exact f.prefixIn

#print axioms count_path
#print axioms path
#print axioms runs
#print axioms prefixIn
end CVPRelease.MoveInit
