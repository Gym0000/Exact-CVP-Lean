import ExactCVP.ReleaseAuxRateChart

/-! # Compositional run of the actual 48-instruction publisher -/

namespace CVPRelease.AuxRate
open LinftySVP.Algorithm (State Program bits)
open AuxPublish (headers index restore width Loaded Published)
open AuxFinish (Problem initClock)
open RSA.RAM.Lib.Compose (mem_rg)
open scoped RSA.Machine.Primitives

variable {P : Program} {s : State} {m l f i : ℕ} {D : Problem m l}

/-- The two moves recover the original count from the live memory
and establish the physical input of the initializer. -/
theorem header_path (d : AuxPublish.Args D f i s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (Transfers.program headers s.pc ++
      Transfers.program index (s.pc+10))) :
    ∃ v, Path headerText P s v headerWrites 12
        (Transfers.price headers (width D (s.mem 150)) + Transfers.price index i.size) ∧
      v.pc = s.pc+12 ∧ Loaded D f i s v := by
  have good : Transfers.valid headers := by
    simp [Transfers.valid,headers,Transfers.src,Transfers.dest,List.nodup_cons]
  have data : Transfers.bounded headers (width D (s.mem 150)) s.mem := by
    simp only [Transfers.bounded,headers,List.forall_mem_cons,List.not_mem_nil,
      IsEmpty.forall_iff,implies_true,and_true]
    change bits (s.mem 160) ≤ _ ∧ bits (s.mem 176) ≤ _ ∧ bits (s.mem 182) ≤ _ ∧
      bits (s.mem 183) ≤ _ ∧ bits (s.mem 161) ≤ _ ∧ bits (s.mem 181) ≤ _ ∧
      bits (s.mem 177) ≤ _ ∧ bits (s.mem 178) ≤ _ ∧ bits (s.mem 150) ≤ _
    rw [d.dim,d.rank,d.matrix,d.target,d.original,d.scale,d.num,d.den]
    simp only [width,show ∀ n : ℕ, bits (n:ℤ) = n.size from fun _ => rfl]
    omega
  obtain ⟨u,r,first,cp⟩ := Transfers.execute good data live (Compile.placed_left site)
  have pc : u.pc = s.pc+10 := r.next
  have keep (j : ℕ) (lo : 150 ≤ j ∨ j = 113) : u.mem j = s.mem j :=
    r.frame _ (by simp [headers,Transfers.touched,Transfers.writes,Transfers.dest];omega)
  have valid : Transfers.valid index := by simp [Transfers.valid,index,Transfers.dest,Transfers.src]
  have small : Transfers.bounded index i.size u.mem := by
    simp only [Transfers.bounded,index,List.forall_mem_cons,List.not_mem_nil,
      IsEmpty.forall_iff,implies_true,and_true]
    change bits (u.mem 173) ≤ _
    rw [keep _ (by decide),d.level]
    exact le_rfl
  have more := Compile.placed_right site
  rw [show (Transfers.program headers s.pc).length = 10 from (Transfers.length ..).trans rfl,
    ← pc] at more
  obtain ⟨v,t,_,send⟩ := Transfers.execute valid small first.live more
  have fixed (j : ℕ) (ok : j ≠ 20 ∧ j ≠ 150) : v.mem j = u.mem j :=
    t.frame _ (by simp [index,Transfers.touched,Transfers.writes,Transfers.dest,ok.1,ok.2])
  have later (j : ℕ) (lo : 151 ≤ j) := (fixed j (by omega)).trans (keep j (by omega))
  have loc : v.pc = u.pc+2 := t.next
  have level : v.mem 150 = u.mem 173 := send (r[150],r[173]) (by decide)
  have count : u.mem 149 = s.mem 150 := cp (r[149],r[150]) (by decide)
  refine ⟨v,(movement r).join (movement t),by rw [loc,pc],
    ⟨d.src.keep (fun j lo _ => later j (by omega)),?_,
      (fixed _ (by decide)).trans ((keep _ (by decide)).trans d.free),
      level.trans ((keep _ (by decide)).trans d.level)⟩,(fixed _ (by decide)).trans count,later⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [fixed _ (by decide)]
  · exact (cp (r[140],r[160]) (by decide)).trans d.dim
  · exact (cp (r[141],r[176]) (by decide)).trans d.rank
  · exact (cp (r[142],r[182]) (by decide)).trans d.matrix
  · exact (cp (r[143],r[183]) (by decide)).trans d.target
  · exact (cp (r[144],r[161]) (by decide)).trans d.original
  · exact (cp (r[145],r[181]) (by decide)).trans d.scale
  · exact (cp (r[146],r[177]) (by decide)).trans d.num
  · exact (cp (r[147],r[178]) (by decide)).trans d.den

theorem publish_path (d : AuxPublish.Args D f i s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (AuxPublish.program s.pc)) :
    ∃ z, Path publishText P s z (publishWrites f) 48 (AuxPublish.cost D f i s.pc (s.mem 150)) ∧
      z.pc = s.pc+48 ∧ Published D f i s z := by
  rw [AuxPublish.program,← List.append_assoc] at site
  obtain ⟨v,front,pc,loaded⟩ := header_path d live (Compile.placed_left site)
  have rest := Compile.placed_right site
  have len : (Transfers.program headers s.pc ++ Transfers.program index (s.pc+10)).length = 12 := by
    rw [List.length_append,Transfers.length,Transfers.length];rfl
  rw [len,← pc] at rest
  obtain ⟨a,init⟩ := AuxFinish.initialize_at loaded.ready front.live (Compile.placed_left rest)
  have middle : Path AuxFinish.initText P v a (AuxFinish.initWrites f) 34
      (initClock f v.pc l i (D.width [])) :=
    ⟨⟨_,init.path.actual⟩,init.path.span.run,Nat.le_mul_of_pos_left _ (by omega),
      init.time,init.path.live⟩
  have high := d.src.high
  have back : a.mem 149 = s.mem 150 := by
    apply Eq.trans _ loaded.count
    apply init.path.actual.frame
    simp [AuxFinish.initWrites,AuxFinish.touched,AuxFinish.repackWrites,mem_rg]
    omega
  have valid : Transfers.valid restore := by
    simp [Transfers.valid,restore,Transfers.dest,Transfers.src]
  have few : Transfers.bounded restore (bits (s.mem 150)) a.mem := by
    simp only [Transfers.bounded,restore,List.forall_mem_cons,List.not_mem_nil,
      IsEmpty.forall_iff,implies_true,and_true]
    change bits (a.mem 149) ≤ _
    rw [back]
  have start : a.pc = v.pc+34 := init.path.pc
  have endpc : a.pc = s.pc+46 := by rw [start,pc]
  have tail := Compile.placed_right rest
  rw [AuxFinish.init_length,← start,← endpc] at tail
  obtain ⟨z,r,_,cp⟩ := Transfers.execute valid few middle.live tail
  have done : z.pc = a.pc+2 := r.next
  have kept (j : ℕ) (ok : j ≠ 20 ∧ j ≠ 150) : z.mem j = a.mem j :=
    r.frame _ (by simp [Transfers.touched,Transfers.writes,restore,Transfers.dest,ok.1,ok.2])
  have old (j : ℕ) (lo : 256 < j) := kept j (by omega)
  have restored : z.mem 150 = a.mem 149 := cp (r[150],r[149]) (by decide)
  have run := front.join (middle.join (movement r))
  rw [pc,← Nat.add_assoc _ (initClock f (s.pc+12) l i (D.width [])) _] at run
  have post := init.post
  refine ⟨z,run,by rw [done,endpc],?_,(kept _ (by decide)).trans post.free,?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals rw [kept _ (by decide)]
    exacts [post.args.rank,post.args.current,post.args.depth,post.args.exponent,post.args.index,
      post.args.confidence,post.args.pointer,post.args.mode]
  · refine ⟨post.saved.toSources.keep (fun j lo _ => old j lo),?_⟩
    exact fun j => (old _ (by omega)).trans (post.saved.block j)
  · intro j le
    exact (old j (by omega)).trans ((post.above j le).trans
      ((loaded.later j (by omega)).trans (d.clean j (by omega))))
  · intro j lo lt
    by_cases e : j = 150
    · subst j; exact restored.trans back
    exact (kept _ (by omega)).trans
      ((post.kept.stable j lo lt).trans (loaded.later j (by omega)))
  · intro j lo lt
    exact (old _ lo).trans ((post.kept.old _ lo lt).trans (loaded.later _ (by omega)))

#print axioms publishText
#print axioms header_path
#print axioms publish_path

end CVPRelease.AuxRate
