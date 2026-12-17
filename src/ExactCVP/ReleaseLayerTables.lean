import ExactCVP.ReleaseLayerWeight
import ExactCVP.ReleaseChartPack
import ExactCVP.ReleaseFreshHead

/-! # One physical level. Share the weight and variance tables. Keep all older data. -/
namespace CVPRelease.LayerTables
open LinftySVP.Algorithm (Program State Memory bits)
open ForestArgs (Args)
open GramCore (Data Column)
open GramRebase (cache Represents)
open Spec (Basis Coeff)
open ChartPack (Plan)
open LayerScale (Feed)
open LayerWeight (Stored)
open PickScan (Fraction)
open FlagImage (Local)
open scoped RSA.Machine.Primitives

def wire : List Transfers.Link :=
  [(r[210],r[184]),(r[212],r[56]),(r[213],r[57])]

def suffix (pc : ℕ) := Transfers.program wire pc ++ ChartPack.image (pc+4)
def program (pc : ℕ) := LayerWeight.program pc ++ suffix (pc+523)

theorem wire_length (pc : ℕ) : (Transfers.program wire pc).length = 4 :=
  (Transfers.length ..).trans rfl

theorem length (pc : ℕ) : (program pc).length = 758 := by
  rw [program,List.length_append,LayerWeight.length,suffix,List.length_append,
    wire_length,ChartPack.image_length]

variable {m k : ℕ}

structure Context (x : Args) (p : Fraction) (G : ℕ) (N m k : ℕ) : Prop where
  cut : k ≤ 15*x.d+x.tail
  high : 265 ≤ x.f
  base : 257 < G
  room : G+CacheRAM.cells (15*x.d+x.tail) ≤ x.f

def plan (x : Args) (p : Fraction) (G N m k : ℕ) (h : Context x p G N m k) :
    Plan x.d x.tail k :=
  ⟨h.cut,G,WeightFrame.frontier x.f m (15*x.d+x.tail) k N,x.n,x.j,
    (SpineRise.target p x.n x.i).num,(SpineRise.target p x.n x.i).den,
    h.base,h.room.trans (Nat.le_add_right ..)⟩

def charge {d r : ℕ} (a : Plan d r k) (C : LevelReuse.Cache (15*d+r)) (pc : ℕ) :=
  Transfers.price wire (a.g.size+bits a.num+bits a.den) + a.cost C (pc+4)

variable {x : Args} {G g ch : ℕ} {p : Fraction} {Q : ℚ} {P : Program}
    {s v u z : State} {X : Data m (15*x.d+x.tail)} {y : Column m} {D : ℤ}
    {xs : List (Coeff (15*x.d+x.tail-k))}
    {A : Basis m (15*x.d+x.tail)} {t : Fin m → ℚ}

structure Kept (s v : State) : Prop where
  low : ∀ i, i < 200 → i ≠ 20 → v.mem i = s.mem i
  high : ∀ i, 256 < i → v.mem i = s.mem i

theorem load (h : Context x p G xs.length m k)
    (res : Stored x X y D k xs p Q s v)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (live : v.halted = false) (site : Guest.Placed P v.pc (Transfers.program wire v.pc)) :
    let a := plan x p G xs.length m k h
    ∃ u, Local P v u (Transfers.price wire (a.g.size+bits a.num+bits a.den)) ∧
      u.pc = v.pc+4 ∧ Kept v u ∧ ChartPack.Input a (cache D X y) u.mem := by
  intro a
  have src := (res.bank 184 (by decide)).trans addr
  have valid : Transfers.valid wire := by
    simp [Transfers.valid,wire,Transfers.src,Transfers.dest,List.nodup_cons]
  have small : Transfers.bounded wire (a.g.size+bits a.num+bits a.den) v.mem := by
    simp only [Transfers.bounded,wire,List.forall_mem_cons,List.not_mem_nil,
      IsEmpty.forall_iff,implies_true,and_true]
    have in1 : bits (v.mem 184) = a.g.size := by rw [src];rfl
    have in2 : bits (v.mem 56) = bits a.num := congrArg bits res.actual.1
    have in3 : bits (v.mem 57) = bits a.den := congrArg bits res.actual.2
    change bits (v.mem 184) ≤ _ ∧ bits (v.mem 56) ≤ _ ∧ bits (v.mem 57) ≤ _
    omega
  obtain ⟨u,r,mv,copy⟩ := Transfers.execute valid small live site
  have keep : Kept v u := by
    constructor <;> intros <;> apply r.frame <;>
      simp [wire,Transfers.touched,Transfers.writes,Transfers.dest] <;> omega
  have out := res.result.ports
  have hold : CacheRAM.Materialized G (cache D X y) u.mem := by
    have := h.base
    have := h.room
    exact SpineRAM.cache_keep cells fun i lo hi =>
      (keep.high i (by omega)).trans (res.earlier i (by omega) (by omega))
  have b : u.mem 210 = v.mem 184 := copy (r[210],r[184]) (by decide)
  have n : u.mem 212 = v.mem 56 := copy (r[212],r[56]) (by decide)
  have d : u.mem 213 = v.mem 57 := copy (r[213],r[57]) (by decide)
  refine ⟨u,mv,r.next,keep,hold,?_,?_,?_,?_,?_,?_,?_,b.trans src,n.trans res.actual.1,
    d.trans res.actual.2⟩
  all_goals rw [keep.low _ (by decide) (by decide)]
  exacts [res.shape.split,res.shape.suffix,res.shape.inner,out.free,out.rank,out.original,out.cut]

structure Finished (x : Args) (X : Data m (15*x.d+x.tail)) (y : Column m) (D : ℤ)
    (k G : ℕ) (xs : List (Coeff (15*x.d+x.tail-k))) (p : Fraction) (Q : ℚ)
    (h : Context x p G xs.length m k) (s z : State) : Prop where
  source : ∃ v, Stored x X y D k xs p Q s v ∧
    (∀ i, 140 ≤ i → i < 200 → i ≠ 155 → i ≠ 157 → i ≠ 158 → z.mem i = v.mem i) ∧
    (∀ i, 256 < i → i < (plan x p G xs.length m k h).F → z.mem i = v.mem i)
  chart : ChartPack.Output (plan x p G xs.length m k h) (cache D X y) z.mem
  clean : Guest.Clean (plan x p G xs.length m k h).next z.mem
  cacheAt : CacheRAM.Materialized G (cache D X y) z.mem

theorem execute (h : Context x p G xs.length m k) (entry : Feed x X y D g ch k xs p s)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q) (site : Guest.Placed P s.pc (program s.pc)) :
    let a := plan x p G xs.length m k h
    ∃ z, Local P s z (LayerWeight.cost x X y D g ch k xs p s.pc +
      charge a (cache D X y) (s.pc+523)) ∧ z.pc = s.pc+758 ∧ Finished x X y D k G xs p Q h s z := by
  intro a
  unfold program suffix at site
  obtain ⟨v,head,pc,res⟩ := LayerWeight.execute entry rep full pos eq (Compile.placed_left site)
  have more := Compile.placed_right site
  rw [LayerWeight.length,← pc] at more
  obtain ⟨u,step,loc,keep,chart⟩ := load h res addr cells head.live (Compile.placed_left more)
  have tail := Compile.placed_right more
  rw [wire_length,← loc] at tail
  obtain ⟨z,j,exec⟩ := ChartPack.placed chart step.live tail
  have last := exec.polynomial.2.2
  have prior := exec.finalFrame
  have fresh : Guest.Clean a.F u.mem :=
    fun i hi => (keep.high _ ((by decide : 256 < 257).trans (a.front.trans_le hi))).trans (res.clean _ hi)
  rw [loc,pc] at last
  refine ⟨z,head.join (step.join last),?_,⟨v,res,?_,?_⟩,exec.output,prior.clean fresh,prior.cache⟩
  · rw [exec.paid.pc,ChartPack.text_size,loc,pc]
  · intro i lo hi n1 n2 n3
    exact (prior.registers _ lo (by omega) n1 n2 n3).trans (keep.low i hi (by omega))
  · intro i lo hi
    exact (prior.older _ lo hi).trans (keep.high i lo)

#print axioms program
#print axioms length
#print axioms load
#print axioms execute
end CVPRelease.LayerTables
