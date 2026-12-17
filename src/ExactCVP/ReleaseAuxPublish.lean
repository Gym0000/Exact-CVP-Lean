import ExactCVP.ReleaseAuxChart
import ExactCVP.ReleaseAuxFinish

/-! # Preserve the child count across a paid eight-word reservation

The table producer leaves the child count at 150. The initializer instead
reads its level index there. Save the count in 149 and restore it before
either arm of the forest can run.
-/
namespace CVPRelease.AuxPublish
open LinftySVP.Algorithm (Program State Memory bits)
open AuxFinish (Problem Kept initProgram initClock)
open FlagImage (Local)
open ForestArgs (emitArgs)
open RSA.RAM.Lib.Compose (mem_rg)
open scoped RSA.Machine.Primitives

def headers : List Transfers.Link :=
  [(r[140],r[160]),(r[141],r[176]),(r[142],r[182]),(r[143],r[183]),
   (r[144],r[161]),(r[145],r[181]),(r[146],r[177]),(r[147],r[178]),(r[149],r[150])]
def index : List Transfers.Link := [(r[150],r[173])]
def restore : List Transfers.Link := [(r[150],r[149])]

def program (pc : ℕ) :=
  Transfers.program headers pc ++ (Transfers.program index (pc+10) ++
  (initProgram (pc+12) ++ Transfers.program restore (pc+46)))

theorem length (pc : ℕ) : (program pc).length = 48 := by
  simp only [program,List.length_append,Transfers.length,AuxFinish.init_length]
  rfl

variable {m l F i : ℕ} {D : Problem m l} {P : Program} {s u v z a : State}
structure Args (D : Problem m l) (F i : ℕ) (s : Memory) : Prop where
  src : D.Sources F s
  clean : Guest.Clean F s
  free : s 113 = (F:ℤ)
  dim : s 160 = (m:ℤ)
  rank : s 176 = (l:ℤ)
  matrix : s 182 = (D.matrix:ℤ)
  target : s 183 = (D.target:ℤ)
  original : s 161 = (D.c.n₀:ℤ)
  scale : s 181 = D.c.e
  num : s 177 = D.c.b
  den : s 178 = D.c.q
  level : s 173 = (i:ℤ)

def width (D : Problem m l) (count : ℤ) :=
  m.size + l.size + D.matrix.size + D.target.size + D.c.n₀.size +
    bits D.c.e + bits D.c.b + bits D.c.q + bits count

def cost (D : Problem m l) (F i pc : ℕ) (count : ℤ) :=
  Transfers.price headers (width D count) + Transfers.price index i.size +
  initClock F (pc+12) l i (D.width []) + Transfers.price restore (bits count)

structure Loaded (D : Problem m l) (F i : ℕ) (s v : State) : Prop where
  ready : AuxFinish.Input D F i v.mem
  count : v.mem 149 = s.mem 150
  later : ∀ j, 151 ≤ j → v.mem j = s.mem j

theorem load (src : Args D F i s.mem) (live : s.halted = false)
    (here : Guest.Placed P s.pc (Transfers.program headers s.pc ++
      Transfers.program index (s.pc+10))) :
    ∃ v, Local P s v (Transfers.price headers (width D (s.mem 150)) +
      Transfers.price index i.size) ∧ v.pc = s.pc+12 ∧ Loaded D F i s v := by
  have valid : Transfers.valid headers := by
    simp [Transfers.valid,headers,Transfers.src,Transfers.dest,List.nodup_cons]
  have small : Transfers.bounded headers (width D (s.mem 150)) s.mem := by
    simp only [Transfers.bounded,headers,List.forall_mem_cons,List.not_mem_nil,
      IsEmpty.forall_iff,implies_true,and_true]
    change bits (s.mem 160) ≤ _ ∧ bits (s.mem 176) ≤ _ ∧ bits (s.mem 182) ≤ _ ∧
      bits (s.mem 183) ≤ _ ∧ bits (s.mem 161) ≤ _ ∧ bits (s.mem 181) ≤ _ ∧
      bits (s.mem 177) ≤ _ ∧ bits (s.mem 178) ≤ _ ∧ bits (s.mem 150) ≤ _
    rw [src.dim,src.rank,src.matrix,src.target,src.original,src.scale,src.num,src.den]
    unfold width
    simp only [show ∀ n : ℕ, bits (n:ℤ) = n.size from fun _ => rfl]
    omega
  obtain ⟨u,r,mv,copy⟩ := Transfers.execute valid small live (Compile.placed_left here)
  have pc : u.pc = s.pc+10 := r.next
  have cut (j : ℕ) (h : 150 ≤ j ∨ j = 113) : u.mem j = s.mem j :=
    r.frame _ (by simp [headers,Transfers.touched,Transfers.writes,Transfers.dest];omega)
  have good : Transfers.valid index := by simp [Transfers.valid,Transfers.dest,Transfers.src,index]
  have few : Transfers.bounded index i.size u.mem := by
    simp only [Transfers.bounded,index,List.forall_mem_cons,List.not_mem_nil,
      IsEmpty.forall_iff,implies_true,and_true]
    change bits (u.mem 173) ≤ _
    rw [cut _ (by decide),src.level];exact le_rfl
  have tail := Compile.placed_right here
  rw [show (Transfers.program headers s.pc).length = 10 from (Transfers.length ..).trans rfl,
    ← pc] at tail
  obtain ⟨v,t,step,send⟩ := Transfers.execute good few mv.live tail
  have keep (j : ℕ) (h : j ≠ 20 ∧ j ≠ 150) : v.mem j = u.mem j :=
    t.frame _ (by simp [index,Transfers.touched,Transfers.writes,Transfers.dest,h.1,h.2])
  have after (j : ℕ) (h : 151 ≤ j) := (keep j (by omega)).trans (cut j (by omega))
  have loc : v.pc = u.pc+2 := t.next
  have cur : v.mem 150 = u.mem 173 := send (r[150],r[173]) (by decide)
  have back : u.mem 149 = s.mem 150 := copy (r[149],r[150]) (by decide)
  refine ⟨v,mv.join step,by rw [loc,pc],⟨src.src.keep (fun j lo _ => after j (by omega)),
    ?_,(keep _ (by decide)).trans ((cut _ (by decide)).trans src.free),
    cur.trans ((cut _ (by decide)).trans src.level)⟩,(keep _ (by decide)).trans back,after⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [keep _ (by decide)]
  · exact (copy (r[140],r[160]) (by decide)).trans src.dim
  · exact (copy (r[141],r[176]) (by decide)).trans src.rank
  · exact (copy (r[142],r[182]) (by decide)).trans src.matrix
  · exact (copy (r[143],r[183]) (by decide)).trans src.target
  · exact (copy (r[144],r[161]) (by decide)).trans src.original
  · exact (copy (r[145],r[181]) (by decide)).trans src.scale
  · exact (copy (r[146],r[177]) (by decide)).trans src.num
  · exact (copy (r[147],r[178]) (by decide)).trans src.den

structure Published (D : Problem m l) (F i : ℕ) (s z : State) : Prop where
  input : ForestArgs.Input (emitArgs D.c.n₀ l i (F+8)) z.mem
  free : z.mem 113 = ((F+8:ℕ):ℤ)
  saved : D.Saved F z.mem
  clean : Guest.Clean (F+8) z.mem
  kept : Kept F s.mem z.mem

theorem execute (src : Args D F i s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (program s.pc)) :
    ∃ z, Local P s z (cost D F i s.pc (s.mem 150)) ∧
      z.pc = s.pc+48 ∧ Published D F i s z := by
  unfold program at site
  rw [← List.append_assoc] at site
  obtain ⟨v,mv,pc,loaded⟩ := load src live (Compile.placed_left site)
  have more := Compile.placed_right site
  have size : (Transfers.program headers s.pc ++ Transfers.program index (s.pc+10)).length = 12 := by
    rw [List.length_append,Transfers.length,Transfers.length];rfl
  rw [size,← pc] at more
  obtain ⟨a,init⟩ := AuxFinish.initialize_at loaded.ready mv.live (Compile.placed_left more)
  have next : a.pc = v.pc+34 := init.path.pc
  have initRun : Local P v a (initClock F (s.pc+12) l i (D.width [])) := by
    rw [← pc]
    exact ⟨⟨34,Nat.le_mul_of_pos_left _ (by omega),init.path.span.run⟩,init.time,init.path.live⟩
  have hi := src.src.high
  have count : a.mem 149 = s.mem 150 := by
    apply Eq.trans _ loaded.count
    apply init.path.actual.frame
    simp [AuxFinish.initWrites,AuxFinish.touched,AuxFinish.repackWrites,mem_rg]
    omega
  have valid : Transfers.valid restore := by
    simp [Transfers.valid,restore,Transfers.src,Transfers.dest]
  have small : Transfers.bounded restore (bits (s.mem 150)) a.mem := by
    simp only [Transfers.bounded,restore,List.forall_mem_cons,List.not_mem_nil,
      IsEmpty.forall_iff,implies_true,and_true]
    change bits (a.mem 149) ≤ _
    rw [count]
  have tail := Compile.placed_right more
  have adr : a.pc = s.pc+46 := by rw [next,pc]
  rw [AuxFinish.init_length,← next,← adr] at tail
  obtain ⟨z,r,run,read⟩ := Transfers.execute valid small initRun.live tail
  have done : z.pc = a.pc+2 := r.next
  have keep (j : ℕ) (h : j ≠ 20 ∧ j ≠ 150) : z.mem j = a.mem j :=
    r.frame _ (by simp [Transfers.touched,Transfers.writes,restore,Transfers.dest,h.1,h.2])
  have old (j : ℕ) (l : 256 < j) : z.mem j = a.mem j := keep j (by omega)
  have equal : z.mem 150 = a.mem 149 := read (r[150],r[149]) (by decide)
  have post := init.post
  refine ⟨z,(mv.join initRun).join run,by rw [done,adr],?_,(keep _ (by decide)).trans post.free,
    ?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals rw [keep _ (by decide)]
    exacts [post.args.rank,post.args.current,post.args.depth,post.args.exponent,post.args.index,
      post.args.confidence,post.args.pointer,post.args.mode]
  · refine ⟨post.saved.toSources.keep (fun j lo _ => old j lo),?_⟩
    intro j
    exact (old _ (by omega)).trans (post.saved.block j)
  · intro j le
    exact (old j (by omega)).trans ((post.above j le).trans
      ((loaded.later j (by omega)).trans (src.clean j (by omega))))
  · intro j lo lt
    by_cases e : j = 150
    · exact e.symm ▸ equal.trans count
    exact (keep _ (by omega)).trans
      ((post.kept.stable j lo lt).trans (loaded.later j (by omega)))
  · intro j lo lt
    exact (old _ lo).trans ((post.kept.old _ lo lt).trans (loaded.later _ (by omega)))

#print axioms execute
#print axioms program
#print axioms load
end CVPRelease.AuxPublish
