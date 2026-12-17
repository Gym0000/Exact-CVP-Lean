import ExactCVP.ReleaseIncumbentRun

/-! # Tick-indexed observations of the actual placed instructions -/

namespace CVPRelease.Incumbent

open CVP.Checks.AVW.Minimum (Coord)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

variable {a b c d T X Y Z w : ℕ} {W : Window} {m u : Memory}
    {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}
    {p : TripleIndex a b c} {q : Option (TripleIndex a b c)} {o : Option (Coord T)}

open Edge (Observed Log)
open Chunks (Access Follows indirect blockLog)

variable {H : Program} {s : State} {l : Log} {r : Fin 256} {yes no t : Text}

theorem observe_on (on : 0 < m r.val) (obs : Observed yes m l) :
    Observed (.ifPos r yes no) m (none :: l) := by
  intro H s hm live here
  obtain ⟨head,_,_,go⟩ := Returning.if_parts here
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let x := testState r.val (s.pc+(lowered no).size+3) s
  have pc : x.pc = s.pc+(lowered no).size+3 := by simp [x,testState_pc,hm,on]
  exact (Follows.jump head).append (test_run live head) (obs H x hm rfl (pc ▸ go))

/-- Deterministic end state of a block, for composing observations
independently of the resource proof. -/
theorem block_end (os : Ops) (det : ∀ op ∈ os, ∀ a, op.lower bank 0 ≠ .fairBit a)
    (live : s.halted = false) (here : At H s.pc (fragment ctl (lowered (block os)) s.pc)) :
    ∃ u, run H (blockLog os s.mem).length s = PMF.pure u ∧
      u.mem = evalBlock os s.mem ∧ u.pc = s.pc + (lowered (block os)).size ∧
      u.halted = false := by
  induction os generalizing s with
  | nil => exact ⟨s,rfl,rfl,rfl,live⟩
  | cons op os ih =>
    let c := Deterministic.atom ctl (op.lower bank 0) (det op List.mem_cons_self)
    have one : run H 1 s = PMF.pure (c.result s) := c.correct H s live here.first
    obtain ⟨u,rest,mem,pc,running⟩ := ih (s := c.result s)
      (fun o ho => det o (List.mem_cons_of_mem _ ho)) (c.result_running s live) here.second
    refine ⟨u,?_,mem,?_,running⟩
    · rw [blockLog,List.length_cons,Nat.add_comm,run_add,one,PMF.pure_bind]
      exact rest
    · rw [pc,c.result_pc, Nat.add_assoc]
      rfl

theorem observe_head (os : Ops) (det : ∀ op ∈ os, ∀ a, op.lower bank 0 ≠ .fairBit a)
    (tail : Observed t (evalBlock os m) l) :
    Observed (.seq (block os) t) m (blockLog os m ++ l) := by
  rintro H s rfl live here
  obtain ⟨u,path,mem,pc,running⟩ := block_end os det live here.first
  exact (Chunks.follows_block os det live here.first).append path
    (tail H u mem running (pc ▸ here.second))

theorem observe_off (os : Ops) (det : ∀ op ∈ os, ∀ a, op.lower bank 0 ≠ .fairBit a)
    (off : ¬0 < m r.val) :
    Observed (.ifPos r yes (block os)) m (none :: (blockLog os m ++ [none,none])) := by
  rintro H s rfl live here
  obtain ⟨head,alt,back,_⟩ := Returning.if_parts here
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let x := testState r.val (s.pc+(lowered (block os)).size+3) s
  have pc : x.pc = s.pc+1 := by simp [x,testState_pc,off]
  have placed : At H x.pc (fragment ctl (lowered (block os)) x.pc) := pc ▸ alt
  obtain ⟨u,path,_,upc,running⟩ := block_end os det rfl placed
  have endCode : At H u.pc
      [.const ctl 1,.jmpPos ctl (s.pc+(lowered (block os)).size+3+(lowered yes).size)] := by
    simpa only [pc,upc] using back
  exact (Follows.jump head).append (test_run live head)
    ((Chunks.follows_block os det rfl placed).append path (Follows.transfer running endCode))

theorem axis_accesses (n gr i dst : Fin 256) (m : Memory) :
    Observed (axis n gr i dst) m (List.replicate 8 none) := by
  let ops := rawOps n gr i dst
  let z := evalBlock ops m
  suffices guard : Observed (.ifPos r[20] (block (lastOps n dst)) .skip) z [none,none,none] from
    observe_head ops (by simp [ops,rawOps,Named.Op.lower]) guard
  by_cases on : 0 < z 20
  · exact observe_on (r := r[20]) on (Observed.ops _ (by simp [lastOps,Named.Op.lower]) rfl)
  · exact observe_off (r := r[20]) [] (by simp) on

theorem lift_accesses (J : Split.IntInput a b c d) (ht : 0 < T) (i : Coord T)
    (lay : Layout W a b c d T X Y Z w) (args : Args d X Y Z g m)
    (ans : BlockABI.Result m (some i)) :
    Observed liftText m (List.replicate 24 none) := by
  obtain ⟨_,x,y,_⟩ := ans
  obtain ⟨l,px,_⟩ := axis_exact r[130] r[138] r[251] r[30] (by decide) (by decide)
    (by decide) (by decide) J.ha ht g.1 i.1 lay.room lay.al lay.tl args.aLen args.side args.gx x
  have al := args.keep (px.frame.mono (show ({20,30,256} : Finset ℕ) ⊆ writes by decide))
  obtain ⟨r,py,_⟩ := axis_exact r[131] r[139] r[252] r[31] (by decide) (by decide)
    (by decide) (by decide) J.hb ht g.2.1 i.2.1 lay.room lay.bl lay.tl al.bLen al.side al.gy
    ((px.frame 252 (by decide)).trans y)
  exact (axis_accesses _ _ _ _ _).seq px rfl
    ((axis_accesses _ _ _ _ _).seq py rfl (axis_accesses r[132] r[140] r[253] r[32] r))

theorem save_accesses (hp : m 22 = J.cost p) (old : Cached J q m) :
    Observed saveText m (List.replicate (saveTicks J.cost q p) none) := by
  cases q with
  | none =>
    change m 141 = 0 at old
    exact observe_off (r := r[141]) installOps (by simp [installOps,Named.Op.lower])
      (by change ¬0 < m 141; omega)
  | some x =>
    have flag : m 141 = 1 := old.1
    have on : 0 < m 141 := by omega
    let z := evalBlock difference m
    have sub : z 23 = J.cost x - J.cost p := by
      simp [z,difference,evalBlock,Named.Op.lower,Op.eval,Finsupp.update_apply,hp,old.2.2.2.2]
    have det : ∀ op ∈ difference, ∀ a, op.lower bank 0 ≠ .fairBit a := by
      simp [difference,Named.Op.lower]
    rw [saveTicks]
    split
    · have off : ¬0 < z 23 := by omega
      exact observe_on (r := r[141]) on (observe_head difference det
        (observe_off (r := r[23]) (yes := block installOps) [] (by simp) off))
    · have go : 0 < z 23 := by omega
      have put : Observed (block installOps) z (List.replicate 5 none) :=
        Observed.ops _ (by simp [installOps,Named.Op.lower]) rfl
      exact observe_on (r := r[141]) on (observe_head difference det
        (observe_on (r := r[23]) (no := .skip) go put))

#print axioms lift_accesses
#print axioms save_accesses

end CVPRelease.Incumbent
