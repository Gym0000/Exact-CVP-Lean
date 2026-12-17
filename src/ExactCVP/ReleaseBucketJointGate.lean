import ExactCVP.ReleaseBucketJointSort

/-! # Counting and emission with the same small scratch bank -/

namespace CVPRelease.BucketJoint

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open BucketDraw (Sample k len ep xp l r h j out)
open FlexBucket (request selected emitted pairedIDs stable overflow)
open Pilot

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)

namespace Narrow

/-- A static check suffices when the effective destinations are direct.
Locality follows from the live return in every enclosing program. -/
theorem direct {w : Window} {m : Memory} {t : Text} {a : ℕ}
    {E F : Finset ℕ} {post : Memory → Prop} (path : Runs w t m a E post)
    (check : ∀ pc x, (fragment ctl (lowered t) pc).all
      (fun op => (writeTarget x op).all (fun d => decide (d ∈ F))) = true) :
    Runs w t m a F post := by
  obtain ⟨z,i,steps,hi,hz,_,_⟩ := path
  have tight : PrefixIn t m i F := by
    intro P s hm live place j hj v hv _ op fetch d hit
    obtain ⟨y, _, _, ok, spans⟩ := steps s hm
    have inside := B.draw_local_fetch place (ticks := i) (by
      intro Q placement u hu
      rw [(spans Q live placement _ le_rfl).run] at hu
      have eq := (PMF.mem_support_pure_iff ..).mp hu
      exact eq.symm ▸ ok live) hj hv fetch
    have allowed := List.all_eq_true.mp (check s.pc v.mem) op inside
    simpa only [hit, Option.all_some, decide_eq_true_eq] using allowed
  refine ⟨z,i,steps,hi,hz,?_,tight⟩
  let s : State := ⟨0,m,false,0,0⟩
  let P := fragment ctl (lowered t) 0
  have place : At P s.pc (fragment ctl (lowered t) s.pc) :=
    LinftySVP.Algorithm.Structured.At.self P
  obtain ⟨v,mem,_,_,spans⟩ := steps s rfl
  have hv : v ∈ (run P i s).support := by rw [(spans P rfl place _ le_rfl).run]; simp
  rw [← mem]
  exact (tight P s rfl rfl place).frame i le_rfl v hv

theorem count {w : Window} {m : Memory} {a : ℕ} {post : Memory → Prop}
    (path : Runs w B.countCode m a (temps ∪ rg 214 2) post) :
    Runs w B.countCode m a (scratch ∪ rg 214 2) post := by
  apply direct path
  intro pc x
  rfl

open Pilot.B

/-- The emit loop has its own nested scratch bounds. Retain its cursor
equation before extending the footprint to the shared register bank. -/
theorem emit_cursor {w : Window} {m : Memory} {u C h j out : ℕ} {f g : Fin u → ℕ}
    (sortedL : SortedAt m h C f) (sortedR : SortedAt m j C g)
    (num : m 204 = (C : ℤ)) (left : m 211 = (h : ℤ))
    (right : m 212 = (j : ℤ)) (dst : m 213 = (out : ℤ))
    (high : 256 < h) (sep : h+C+C+u ≤ j) (stopAt : j+C+C+u ≤ out)
    (endAt : out+2*B.cost C f g ≤ w.hi) :
    Runs w emitCode m
      (18*C + 11*(∑ c ∈ Finset.range C, (B.ids f c).length) + 10*B.cost C f g + 12)
      (scratch ∪ rg out (2*B.cost C f g)) (Emit.Written out (B.pairs C f g)) := by
  have setup := Emit.init_run high sep stopAt (by omega : out ≤ w.hi)
    num left right dst sortedL sortedR
  have run : Runs w emitCode m
      (18*C + 11*Emit.scans f 0 C + 10*(Emit.remaining f g 0 C).length + 12)
      (Emit.area 36 out (Emit.remaining f g 0 C).length)
      (Emit.Written out (Emit.remaining f g 0 C)) := by
    apply Emit.prepare (s := 31)
      (b := 18*C + 11*Emit.scans f 0 C + 10*(Emit.remaining f g 0 C).length + 3)
      setup _ (by decide) (by omega)
    · rintro z _ ⟨ptr, count, idx, tabs⟩
      exact Emit.loop_run high sep stopAt
        (by rw [Emit.remaining_eq, Emit.pairs_length]; exact endAt)
        (Nat.zero_add C) ptr count (by simpa using idx) tabs
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Emit.area_mem]
      omega
  rw [Emit.remaining_eq, Emit.pairs_length, Emit.scans_eq] at run
  apply run.mono _ le_rfl (fun _ _ h => h)
  intro i hi
  rw [Emit.area_mem] at hi
  rw [Finset.mem_union, mem_scratch, mem_rg]
  omega

variable {u n d : ℕ} (I : FlexBucket.Batch u n d) {m : Memory}

/-- Retain the actual register 20 result on the emitting branch.
On rejection the header alone determines the next free address. -/
def Answer (z : Memory) : Prop :=
  I.Answer z ∧ (I.K ≤ I.Q → z 20 = ((I.out + 2*I.K : ℕ) : ℤ))

def writes : Finset ℕ :=
  scratch ∪ rg 214 2 ∪ rg 220 2 ∪ rg I.l (I.out-1-I.l) ∪ rg I.out (2*I.emitted)

theorem mem_writes {a : ℕ} : a ∈ writes I ↔
    (20 ≤ a ∧ a < 46) ∨ a = 256 ∨ (214 ≤ a ∧ a < 216) ∨
    (220 ≤ a ∧ a < 222) ∨ (I.l ≤ a ∧ a < I.out-1) ∨
    (I.out ≤ a ∧ a < I.out+2*I.emitted) := by
  simp only [writes, Finset.mem_union, mem_scratch, mem_rg]
  omega

theorem subset : writes I ⊆ I.Writes := by
  intro a ha
  rw [I.mem_writes]
  rw [mem_writes] at ha
  omega

theorem gate (good : R.Good u d) (hp : 258 ≤ I.p) (tables : I.Sorted m) :
    Runs I.win (B.countThen B.emitCode) m (11*(2^d+1)+3+29*(u+I.emitted+1))
      (writes I) (Answer I) := by
  obtain ⟨hd,left,right⟩ := tables
  obtain ⟨_,_,_,rc,rq,_,_,_,_,_,ph,pj,pout⟩ := id hd
  have high := I.low_h hp
  have pow0 : (0:ℤ) ≤ ((2^d:ℕ):ℤ) := Int.natCast_nonneg _
  have endh : I.h+2^d+2^d+u = I.j := rfl
  have hin : 512+I.Q+2*u*u+I.j+2^d+2^d+u ≤ I.win.hi := by
    have := I.address_fit good
    unfold FlexBucket.Batch.out at this
    omega
  have scan := count (B.count_run left.1 right.1 rc rq ph pj high le_rfl hin I.wide)
  have sub : scratch ∪ rg 214 2 ⊆ writes I :=
    fun a ha => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
  rw [Nat.add_assoc (11*_) 3]
  apply (scan.mono sub le_rfl (fun z fr hz => And.intro fr hz)).seq_same
  rintro z _ ⟨fr,total,flag⟩
  change z 214 = (I.K : ℤ) at total
  change z 215 = if I.K ≤ I.Q then 1 else 0 at flag
  have keep (a : ℕ) (ha : a < 214 ∧ 200 ≤ a ∨ 256 < a) : z a = m a :=
    fr a (by simp only [Finset.mem_union, mem_scratch, mem_rg]; omega)
  have dest := (keep 213 (by decide)).trans pout
  by_cases ok : I.K ≤ I.Q
  · rw [ite_eq_left ok] at flag
    have le : I.out+2*I.K ≤ I.win.hi := by
      have := I.address_fit good
      have := I.K_le
      rw [Nat.mul_assoc 2 u u] at *
      omega
    have em := emit_cursor
      (R.sortedKeep left (fun a ha _ => keep a (by omega)))
      (R.sortedKeep right (fun a ha _ => keep a (by omega)))
      ((keep 204 (by decide)).trans rc) ((keep 211 (by decide)).trans ph)
      ((keep 212 (by decide)).trans pj) dest (by omega) le_rfl (Nat.le_succ _) le
    have on := B.gate_ifPos_run (r := 215) (no := .skip) (by omega : 256 < I.win.hi)
      (by change 0 < z 215; omega)
      (by change bits (z 215) ≤ _; rw [flag]; exact address_word (i := 1) (by omega)) em
    have emit : I.emitted = I.K := ite_eq_left ok
    rw [emit]
    apply on.mono
    · intro i hi
      rw [mem_writes, emit]
      simp only [Finset.mem_union, mem_scratch, mem_rg] at hi
      change (20 ≤ i ∧ i < 46 ∨ i = 256) ∨ I.out ≤ i ∧ i < I.out + 2*I.K at hi
      omega
    · have := good.buckets
      have := B.Emit.total_ids_le (2^d) I.f
      unfold FlexBucket.Batch.K
      omega
    · rintro v frame ⟨cursor,pairs⟩
      rw [B.Emit.pairs_length] at cursor
      have save (i : ℕ) (lo : 213 ≤ i) (hi : i ≤ 215) : v i = z i :=
        frame i (by have := I.low_l hp; have := I.out_eq
                    simp only [Finset.mem_union, mem_scratch, mem_rg]; omega)
      rw [Answer, FlexBucket.Batch.Answer, FlexBucket.Batch.result, ite_eq_left ok, ite_eq_left ok]
      exact ⟨⟨(save 213 le_rfl (by decide)).trans dest, (save 214 (by decide) (by decide)).trans total,
        (save 215 (by decide) le_rfl).trans flag, pairs⟩, fun _ => cursor⟩
  · rw [ite_eq_right ok] at flag
    have skip := B.gate_skip_run (body := B.emitCode) (r := 215) (by omega : 256 < I.win.hi)
      (by change ¬ 0 < z 215; omega) (by change bits (z 215) ≤ _; rw [flag]; exact Nat.zero_le _)
    apply skip.mono (Finset.singleton_subset_iff.mpr (sub (Finset.mem_union_left _ control)))
      (Nat.le_add_right ..)
    rintro v _ rfl
    rw [Answer, FlexBucket.Batch.Answer, FlexBucket.Batch.result, ite_eq_right ok, ite_eq_right ok]
    refine ⟨⟨?_, ?_, ?_, fun i => Fin.elim0 i⟩, fun ho => (ok ho).elim⟩ <;>
      simp [Finsupp.update_apply, show ctl = 256 from rfl, dest, total, flag]

#print axioms direct
#print axioms count
#print axioms emit_cursor
#print axioms gate

end Narrow
end CVPRelease.BucketJoint
