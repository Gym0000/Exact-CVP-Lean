import ExactCVP.ReleaseAuxRowsBoundary

/-! # Live callers with stale storage and a following load -/

namespace CVPRelease.AuxRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber (Maps)
open EndLeaf (Request shortHost)
open GramRebase (Represents cache)
open ShearRAM (rowLen batchText batchTicks batchWrites)

open LinftySVP.Algorithm (init run_one step_deterministic deterministicState run_add)
open EndLeaf.Boundary (host host_at)

namespace Boundary

/-- The very next caller instruction reads the numerator of the
highest requested coordinate through the published register. -/
theorem consume {P : Program} {s : State} {base : ℕ} {num : ℤ}
    (live : s.halted = false) (get : P[s.pc]? = some (.load 90 155))
    (ptr : s.mem 155 = base) (value : s.mem base = num) :
    ∃ z, run P 1 s = PMF.pure z ∧ z.pc = s.pc+1 ∧ z.mem 90 = num ∧
      z.time = s.time + instructionCost s.mem (.load 90 155) := by
  refine ⟨deterministicState s (.load 90 155),?_,rfl,?_,rfl⟩
  · rw [run_one, step_deterministic P s _ live get (by simp) (by simp)]
  · change (s.mem.update 90 (s.mem (s.mem 155).toNat)) 90 = num
    simp [ptr,value]

/-- The target buffer starts immediately after two three-word lines.
The square begins immediately after the two targets. Both destinations
may contain arbitrary prior values. -/
theorem signed_run (old : Memory) (pc clock peak : ℕ) (tail : Program) :
    let P := host pc text (.load 90 155 :: tail)
    ∃ u, Input C signed.hk 18 258 266 u ∧
      WordsAt u 258 [144,144,0,0,20736,20736,-72,13824] ∧
      (∀ i ≥ 266, u i = old i) ∧
      let s := {init u with pc := pc, time := clock, peak := peak}
      ∃ z k, Execution C signed 258 266 P s z k ∧
        run P k s = PMF.pure z ∧ z.pc = pc+221 ∧
        WordsAt z.mem 266 [1,0,0, 0,1,0, 0,0,1] ∧
        z.mem 155 = 278 ∧ z.mem 113 = 294 ∧
        WordsAt z.mem 278 [2,3,0,1,0,1,1,1, -1,2,0,1,1,1,0,1] ∧
        z.mem 157 = old 157 ∧ z.mem 158 = old 158 ∧ z.mem 257 = old 257 ∧
        (Guest.Clean 266 old → Guest.Clean 294 z.mem) ∧
        ForHeaders signed 266 z.mem ∧
        z.time ≤ clock + polynomial 3 2 19 15 (266:ℕ).size pc.size ∧
        ∃ w, run P (k+1) s = PMF.pure w ∧ w.mem 90 = 2 ∧ w.pc = pc+222 ∧
          w.time = z.time + instructionCost z.mem (.load 90 155) := by
  intro P
  obtain ⟨u,h,fr,dirty,fresh⟩ := packed_input C signed.hk 18 (src := 258) (F := 266)
    (by decide) (by decide) old
  obtain ⟨_,_,raw,bits,rows⟩ := signed_words
  have data := (packed_iff.mp h.toPacked).2.2
  rw [raw] at data
  refine ⟨u,h,data,dirty,?_⟩
  intro s
  obtain ⟨z,k,e⟩ := placed (s := s) rfl rfl represents full h rfl
    (host_at pc text (.load 90 155 :: tail))
  have out := e.result
  have mat : zm (Shear.T signed.M signed.J) = [1,0,0, 0,1,0, 0,0,1] := by decide
  have table : WordsAt z.mem 278 [2,3,0,1,0,1,1,1, -1,2,0,1,1,1,0,1] :=
    rows ▸ out.rows
  have limit : Bounded C signed.hk 15 := bounded_iff.mpr bits.le
  have pay := (e.polynomial_bound limit).2.1
  have nextPC : z.pc = pc+221 := e.paid.pc
  have fetch : P[z.pc]? = some (.load 90 155) := by
    let head := shortHost pc (image pc)
    have len : head.length = pc+221 := by
      simp only [head, shortHost, List.length_append, List.length_replicate, image_length]
    change (head ++ (.load 90 155 :: tail))[z.pc]? = _
    rw [nextPC, List.getElem?_append_right (by omega), len, Nat.sub_self]
    rfl
  obtain ⟨w,step,pc',top,time⟩ := consume e.paid.live fetch
    (show z.mem 155 = ((278:ℕ) : ℤ) from out.base) (wordsAt_cons.mp table).1
  refine ⟨z,k,e,e.paid.returned,nextPC,mat ▸ out.matrix,out.base,out.free,table,?_,?_,?_,
    fun clean => out.clean (fresh clean),out.headers rfl,pay.time,
    w,(e.paid.resume 1).trans step,top,by rw [pc',nextPC],time⟩
  · exact (out.frame.regs _ (by decide) (by decide) (by decide) (by decide)).trans
      (fr _ (by decide))
  · exact (out.frame.regs _ (by decide) (by decide) (by decide) (by decide)).trans
      (fr _ (by decide))
  · exact (out.frame.old _ le_rfl (by decide)).trans (fr _ (by decide))

def noRows : Request 0 3 3 0 :=
  ⟨signed.A,by decide,signed.t,signed.Q,0,0,1,[fun _ => 0],by decide,signed.M⟩

/-- Zero cut at positive rank, at the lower address boundary. The
reader's original-rank field is zero and no variance data is installed. -/
theorem positive_rank_empty_cut (old : Memory) (pc : ℕ) (tail : Program) :
    let P := host pc text tail
    ∃ u, (∀ a ≥ 257, u a = old a) ∧
      let s := {init u with pc := pc}
      ∃ z k, Execution C noRows 258 258 P s z k ∧ run P k s = PMF.pure z ∧
        z.mem 155 = 270 ∧ z.mem 113 = 270 ∧
        WordsAt z.mem 258 [1,0,0, 0,1,0, 0,0,1] ∧
        ∀ i ≤ k, ∀ x ∈ (run P i s).support, ∀ a ≥ 270, x.mem a = old a := by
  intro P
  obtain ⟨u,h,fr,dirty,_⟩ := packed_input C noRows.hk 0 (src := 258) (F := 258)
    (by decide) (by decide) old
  refine ⟨u,fun a ha => fr _ ?_,?_⟩
  · simp only [registers, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
    omega
  intro s
  obtain ⟨z,k,e,path,square,start,stop,keep⟩ := zero_cut (q := noRows) (s := s)
    rfl represents full (src := 258) (F := 258) (by decide) le_rfl
    h.level h.free h.rank h.base h.cut rfl (host_at pc text tail)
  have eq : zm (Shear.T noRows.M noRows.J) = [1,0,0, 0,1,0, 0,0,1] := by decide
  exact ⟨z,k,e,path,start,stop,eq ▸ square,
    fun i hi x hx a ha => (keep i hi x hx a ha).trans (dirty a (by omega))⟩

#print axioms consume
#print axioms signed_run
#print axioms positive_rank_empty_cut

end Boundary
end CVPRelease.AuxRows
