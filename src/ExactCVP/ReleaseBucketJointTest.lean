import ExactCVP.ReleaseBucketJointConnect

/-! # Raw-entry boundary checks at a relocated PC -/

namespace CVPRelease.BucketJoint

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open BucketDraw (Sample k len ep xp l r h j out)
open FlexBucket (request selected emitted pairedIDs stable overflow)
open Pilot


open BucketDraw (ticks)
open R.Check (readWords positions)
open CVP.Recombination (Draw)

namespace Test

variable {P : Program} {t : State} {p Q n b : ℕ}

/-- Every one-row input is deterministic. The sole occurrence matches
itself, even with no columns. The empty tape need not be allocated. -/
theorem singleton (x : Coeff n) (h : Input b p Q [x] t.mem)
    (live : t.halted = false) (place : At P t.pc (program t.pc)) :
    len 1 n = 0 ∧ BucketDraw.Silent P t 37 ∧
    ∃ i z, run P i t = PMF.pure z ∧ z.pc = t.pc+323 ∧
      z.mem 206 = (p:ℤ) ∧ z.mem 207 = (p:ℤ) ∧ z.mem 208 = (p:ℤ) ∧
      z.mem 213 = ((p+n+9 : ℕ) : ℤ) ∧ z.mem 214 = 1 ∧
      readWords z.mem = (if 1 ≤ Q then (true,1,[(0,0)]) else (false,1,[])) ∧
      Edge.TableAt z.mem p (fun _ : Fin 1 => fun j => x j % 2 + 1) := by
  obtain ⟨silent,_,v,eq,_⟩ := BucketDraw.zero_bits h.high h.entry live (split place).1
  obtain ⟨start,finish,duration,d⟩ := path h live place
  let a : Sample [x].length n := (0,0)
  have got := d.first.physical (Truncate.mem_uniform a)
  have tick : ticks [x].length n = 37 := BucketDraw.ticks_one n
  rw [tick,eq] at got
  have same : start a = v := (PMF.mem_support_pure_iff ..).mp got
  have res := d.paid a
  have hz := res.output.result
  have pc := res.pc
  have count : (TileRows.hashPairs a [x]).length = 1 := by
    change (TileRows.hashPairs (k := 0) a [x]).length = 1
    rfl
  have order : (stable a [x]).map positions = [(0,0)] := by
    change (stable (k := 0) a [x]).map positions = [(0,0)]
    rfl
  have desc : BucketDraw.Desc (finish a).mem 1 n Q p := res.output.loaded.1
  simp only [BucketDraw.Desc,xp,ep,l,r,BucketDraw.h,j,out,BucketDraw.k_one,Nat.zero_mul,
    Nat.one_mul,Nat.add_zero,pow_zero,Nat.add_assoc] at desc
  obtain ⟨_,_,_,_,_,off,mat,par,_,_,_,_,ptr⟩ := desc
  refine ⟨BucketDraw.len_one n,silent,total duration a,finish a,?_,pc,off,mat,par,?_,?_,?_,?_⟩
  · rw [total,LinftySVP.Algorithm.run_add,tick,eq,PMF.pure_bind,← same,(d.tail a).ret.result]
  · rw [ptr]; omega
  · rw [hz.count,count]; rfl
  · rw [hz.words,selected,count]
    by_cases ok : 1 ≤ Q
    · rw [ite_eq_left ok, ite_eq_left ok, decide_eq_true ok, order]
    · rw [ite_eq_right ok, ite_eq_right ok, decide_eq_false ok, List.map_nil]
  · have parity := res.output.parity
    change Edge.TableAt _ (xp 1 n p) _ at parity
    rw [BucketDraw.xp_eq,BucketDraw.len_one,Nat.add_zero] at parity
    intro i j
    fin_cases i
    exact parity 0 j

/-- Test image with a nonzero base PC. -/
def host : Program := List.replicate 17 (.halt) ++ program 17

theorem placed : At host 17 (program 17) := by
  have h : At host 0 (List.replicate 17 (.halt) ++ program 17) :=
    LinftySVP.Algorithm.Structured.At.self _
  simpa using h.right

def rows : List (Coeff 2) := [![-3,-2]]

/-- Start from any memory, changing just the two coefficients and the
five raw input words. Source and destination are adjacent. -/
noncomputable def start (m : Memory) (Q clock peak : ℕ) : State :=
  let x := (m.update 258 (-3)).update 259 (-2)
  let y := ((x.update 100 1).update 101 2).update 102 Q
  ⟨17, (y.update 103 258).update 104 260, false, clock, peak⟩

theorem raw (m : Memory) (Q clock peak : ℕ) :
    Input 258 260 Q rows (start m Q clock peak).mem := by
  refine ⟨by decide,le_rfl,by decide,?_,?_⟩
  · constructor <;> norm_num [start,rows,Finsupp.update_apply]
  · intro i j
    change Fin 1 at i
    fin_cases i
    fin_cases j <;> norm_num [start,Finsupp.update_apply] <;> rfl

theorem negative (m : Memory) (Q clock peak : ℕ) :
    ∃ i z, run host i (start m Q clock peak) = PMF.pure z ∧ z.pc = 340 ∧
      z.mem 260 = 2 ∧ z.mem 261 = 1 ∧ z.mem 213 = 271 ∧ z.mem 214 = 1 ∧
      readWords z.mem = (if 1 ≤ Q then (true,1,[(0,0)]) else (false,1,[])) := by
  obtain ⟨_,_,i,z,run,pc,_,_,_,ptr,cnt,ans,par⟩ :=
    singleton ![-3,-2] (raw m Q clock peak) rfl placed
  exact ⟨i,z,run,pc,par 0 0,par 0 1,ptr,cnt,ans⟩

/-- Six rows, two of them equal, exercise both bits of the hash. The
same draw has ten ordered pairs on either side of the inclusion threshold. -/
theorem repeated (h : Input b p Q FlexBucket.Test.rows t.mem)
    (live : t.halted = false) (place : At P t.pc (program t.pc)) :
    ∃ μ, Joint P t b p Q FlexBucket.Test.rows μ ∧
      ∃ x ∈ μ.support, x.value = FlexBucket.Test.draw ∧
        x.state.mem 206 = ((p+4 : ℕ):ℤ) ∧ x.state.mem 208 = ((p+6 : ℕ):ℤ) ∧
        x.state.mem 214 = 10 ∧ x.state.mem (p+58) = t.mem (p+58) ∧
        (Q = 10 → readWords x.state.mem = (true,10,FlexBucket.Test.expected) ∧
          x.state.mem 20 = ((p+79 : ℕ):ℤ) ∧ next x.state.mem = p+79) ∧
        (Q = 9 → readWords x.state.mem = (false,10,[]) ∧ next x.state.mem = p+59 ∧
          ∀ i ≥ p+59, x.state.mem i = t.mem i) := by
  obtain ⟨μ,d⟩ := joint h live place
  obtain ⟨x,hx,eq,paid⟩ := d.realize FlexBucket.Test.draw
  have answer : FlexBucket.Result (k := 2) p Q FlexBucket.Test.draw FlexBucket.Test.rows x.state.mem :=
    paid.output.result
  have ds := (FlexBucket.Test.layout.mp paid.output.loaded).1
  obtain ⟨_,_,_,_,_,off,_,par,_⟩ := ds
  have cnt := FlexBucket.Test.count
  have length : (TileRows.hashPairs FlexBucket.Test.draw FlexBucket.Test.rows).length = 10 := cnt
  have ptr : pointer x.state.mem = p+59 := paid.output.base
  have stop : next x.state.mem =
      p+59+2*emitted Q FlexBucket.Test.draw FlexBucket.Test.rows := paid.output.stop
  refine ⟨μ,d,x,hx,eq,off,par,?_,?_,?_,?_⟩
  · rw [answer.count,length]; rfl
  · have := paid.high
    exact paid.frame.high _ (by omega) (.inr (.inl (by
      change p+58 = p+59-1
      omega)))
  · intro cutoff
    have ok := length.trans_le cutoff.ge
    have success := answer.accept ok
    have cursor := paid.output.cursor ok
    have words := success.2.2.1
    rw [length,FlexBucket.Test.order] at words
    change x.state.mem 20 = ((p+59+2*emitted Q FlexBucket.Test.draw FlexBucket.Test.rows : ℕ):ℤ)
      at cursor
    rw [emitted,ite_eq_left ok,length] at cursor stop
    exact ⟨words,cursor,stop⟩
  · intro cutoff
    have excess : Q < (TileRows.hashPairs FlexBucket.Test.draw FlexBucket.Test.rows).length := by omega
    have reject := answer.reject excess
    have words := reject.2.2.1
    rw [length] at words
    obtain ⟨_,_,_,_,zero,untouched⟩ := paid.rejection reject.1
    rw [ptr] at zero untouched
    exact ⟨words,zero,untouched⟩

/-- With no columns, only the single offset is random. Both alternatives
occur in the same exit law, and zero matches succeeds with a zero quota. -/
theorem no_columns (xs : List (Coeff 0)) (two : xs.length = 2)
    (h : Input b p 0 xs t.mem) (live : t.halted = false)
    (place : At P t.pc (program t.pc)) :
    ∃ μ, Joint P t b p 0 xs μ ∧
      (∃ x ∈ μ.support, readWords x.state.mem = (true,0,[])) ∧
      (∃ x ∈ μ.support, readWords x.state.mem = (false,4,[])) := by
  obtain ⟨μ,d⟩ := joint h live place
  have data : xs = [(0 : Coeff 0),0] := by
    apply List.ext_getElem
    · exact two
    intro i hi hj
    funext j
    exact Fin.elim0 j
  subst xs
  let shift : Sample 2 0 := (0, fun _ => 1)
  let same : Sample 2 0 := (0, fun _ => 0)
  obtain ⟨x,hx,_,a⟩ := d.realize shift
  obtain ⟨y,hy,_,e⟩ := d.realize same
  refine ⟨μ,d,⟨x,hx,?_⟩,y,hy,?_⟩
  · rw [a.output.result.words]; decide
  · rw [e.output.result.words]; decide

end Test

#print axioms Test.host
#print axioms Test.singleton
#print axioms Test.negative
#print axioms Test.repeated
#print axioms Test.no_columns

end CVPRelease.BucketJoint
