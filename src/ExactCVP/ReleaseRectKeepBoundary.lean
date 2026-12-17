import ExactCVP.ReleaseRectKeepTagged

/-!
# Unconditional physical boundary test

This test uses the real save, setup, decoder and reload. Between setup
and decoding a short deterministic block overwrites the pointer, both
ends of the bank, and the balance. It chooses two nonzero indices and
advances the frontier to 777. The full stochastic image is tested separately.
-/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → writeAddr
namespace Boundary
open RectSetup.Boundary (bases cleared data rows shift words signed flat emptyImages zeros
  repeated flatState flatRaw)
open RecoverRows.Boundary (caller)
open LinftySVP.Algorithm (init_wellFormed run_add)

open CVP.Checks.AVW.Vectors (TripleIndex)

def embed (code : Program) : Program :=
  [.halt, .halt] ++ code ++ [.const 111 (-1), .halt]

theorem here (code : Program) : Guest.Placed (embed code) 2 code :=
  Dock.placed_between [.halt, .halt] code [.const 111 (-1), .halt]

theorem next (code : Program) : (embed code)[2+code.length]? = some (.const 111 (-1)) := by
  have len : (([.halt, .halt] : Program) ++ code).length = 2 + code.length := List.length_append
  rw [embed, List.getElem?_append_right len.le, len, Nat.sub_self]
  rfl

def clobber : Ops :=
  [.const r[126] (-19), .const r[214] (-23), .const r[134] (-3), .const r[135] (-2),
   .const r[199] (-4), .const r[141] 1, .const r[142] 1, .const r[143] 1,
   .const r[144] 0, .const r[111] 777]

def choice : TripleIndex 2 3 1 := (1,1,0)

theorem decoded : rows.decode shift choice 0 = 6 := by
  change Twice.recover shift ![1] ![1] ![1] ![-3] ![5] 0 = 6
  rfl

structure Damage (m : Memory) : Prop where
  pointer : m 126 = -19
  wrong : m 214 = -23
  first : m 134 = -3
  balance : m 135 = -2
  last : m 199 = -4
  flag : m 141 = 1
  selected : Incumbent.TripleAt choice m
  frontier : m 111 = 777

theorem damage (m : Memory) :
    ∃ u, Spill.Checked (window 285 1 10) clobber m u (rg 100 115) ∧ Damage u := by
  have safe : safeBlock (window 285 1 10) clobber m := by
    simp [clobber, safeBlock, safeOp, Named.Op.lower, instr, operands, memoryAddresses]
    decide
  have wr : writesIn (rg 100 115) clobber m := by
    simp [clobber, writesIn, Named.Op.lower, writeAddr, mem_rg]
  refine ⟨_, ⟨safe, wr, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩⟩
  all_goals simp [clobber, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, choice]

def test : Program := enterCode ++ (RectSetup.code 202 ++
  (image clobber ++ (RecoverRows.code 250 ++ leaveCode)))

theorem test_length : test.length = 517 := by
  simp only [test, List.length_append, enter_size, leave_size,
    RectSetup.length, RecoverRows.length]
  rfl

theorem join {H : Program} {s t u : State} {i j : ℕ}
    (a : run H i s = PMF.pure t) (b : run H j t = PMF.pure u) :
    run H (i+j) s = PMF.pure u := by
  rw [run_add, a, PMF.pure_bind, b]

/-- A deterministic placed path up to the actual decoder exit. -/
theorem before_reload (old : ℕ → ℤ) :
    let s := caller 285 (words old)
    ∃ v, run (embed test) 306 s = PMF.pure v ∧ v.pc = 312 ∧ v.halted = false ∧
      Damage v.mem ∧ v.mem 264 = 351 ∧ v.mem 351 = 6 ∧ v.mem 257 = old 257 ∧
      Saved 285 s.mem v.mem ∧ Guest.Placed (embed test) v.pc leaveCode := by
  intro s
  have site := here test
  unfold test at site
  obtain ⟨t, e⟩ := enter_placed (s := s) (signed old) rfl (Compile.placed_left site)
  have tail := Compile.placed_right site
  rw [enter_size] at tail
  have pc : t.pc = 202 := e.path.pc
  obtain ⟨a, setup⟩ := RectSetup.placed e.ready e.path.live
    (e.path.well (init_wellFormed s.mem)) (H := embed test)
    (by rw [pc]; exact Compile.placed_left tail)
  have rest := Compile.placed_right tail
  rw [RectSetup.length] at rest
  have pc' : a.pc = 240 := by rw [setup.physical.pc, pc]
  obtain ⟨u, cert, bad⟩ := damage a.mem
  obtain ⟨b, overwrite, eq⟩ := place cert (show clobber.length = 10 from rfl)
    setup.physical.live (H := embed test) (by rw [pc']; exact Compile.placed_left rest)
  subst u
  have last := Compile.placed_right rest
  rw [show (image clobber).length = 10 from rfl] at last
  have pc'' : b.pc = 250 := by rw [overwrite.pc, pc']
  have ready := setup.ready.ready.prior (u := b.mem)
    (fun j _ _ => overwrite.frame _ (by rw [mem_rg]; omega))
  obtain ⟨v, dec⟩ := RecoverRows.placed ready bad.selected overwrite.live (H := embed test)
    (by rw [pc'']; exact Compile.placed_left last)
  have vpc : v.pc = 312 := by rw [dec.physical.pc, pc'']
  have endSite := Compile.placed_right last
  rw [RecoverRows.length] at endSite
  have keep (i : ℕ) (lo : 100 ≤ i) (hi : i < 256) : v.mem i = b.mem i :=
    dec.result.frame i (by rw [RecoverRows.mem_writes]; change ¬(_ ∨ 351 ≤ i ∧ i < 351+1); omega)
  have prior (i : ℕ) (lo : 257 ≤ i) (hi : i < 351) (other : i = 257 ∨ 265 ≤ i) :
      v.mem i = t.mem i := by
    have fr : v.mem i = b.mem i := dec.result.frame _
      (by rw [RecoverRows.mem_writes]; change ¬(_ ∨ 351 ≤ i ∧ i < 351+1); omega)
    exact fr.trans ((overwrite.frame _ (by rw [mem_rg]; omega)).trans
      (setup.path.frame _ (by rw [RectSetup.mem_writes]; omega)))
  have gap : t.mem 257 = s.mem 257 :=
    e.path.frame _ (by rw [mem_enter]; decide)
  refine ⟨v, join (join (join e.path.run_eq setup.run_eq) overwrite.run_eq) dec.run_eq, vpc,
    dec.physical.live, ?_, dec.result.data.data.header.dst, (dec.result.stored 0).trans decoded,
    (prior _ le_rfl (by decide) (.inl rfl)).trans gap, ?_, by rw [vpc]; exact endSite⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, dec.result.selected, dec.result.frontier.trans bad.frontier⟩
    all_goals rw [keep _ (by decide) (by decide)]
    all_goals first | exact bad.pointer | exact bad.wrong | exact bad.first |
      exact bad.balance | exact bad.last | exact bad.flag
  · intro i lt
    exact (prior _ (by omega) (by omega) (.inr (by omega))).trans (e.saved i lt)

#print axioms clobber
#print axioms test
#print axioms before_reload

end Boundary

end CVPRelease.RectKeep

