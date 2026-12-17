import ExactCVP.ReleaseGroupCall
import ExactCVP.ReleaseGroupWinner

/-! # Passing the restored row and caller to the strict score comparison -/
namespace CVPRelease.GroupVisit
open LinftySVP.Algorithm (Program State Memory)
open GroupGate (Data)
open GroupState (Store Room AtPC)
open GroupEngine (Budget OutputRow)
open Spec (Basis Coeff)
open GroupWinner (Invariant Args Post)
open OnlineLimit (improve)
open FlagImage (Local)

variable {m n : ℕ}

def scoreCost (D : Data m n) (b : Budget) (L : ℕ) :=
  GroupWinner.fee D.c (D.p+b.growth) L b.width m n D.v D.Q

variable {D : Data m n} {a : D.Draw} {A : Basis m n} {t t₁ t₂ : Fin m → ℚ}
    {s z q v y : State} {P Z : Program} {x : Option (Coeff n)} {b : Budget}
    {step j f c i target w bill p F : ℕ} {ds : List (Coeff n)} {d row : Coeff n}

theorem previous (h : Store D a P s A t b step ds c x z.mem j f) :
    Invariant f b.width A t x z.mem := by
  cases x with
  | none => exact GroupWinner.empty_iff.mpr h.result
  | some x =>
    obtain ⟨on,r,ptr,hi,room,data,fit⟩ := h.result
    exact GroupWinner.present_iff.mpr ⟨r,on,ptr,h.score x rfl,hi,room,data,fit⟩

theorem actual {u : Memory} (h : Invariant f b.width A t x u) :
    OutputRow n b.width f u x ∧
      ∀ y, x = some y → u 185 = CVPBase.Distance.key A t y := by
  cases x with
  | none => exact ⟨GroupWinner.empty_iff.mp h,fun _ eq => nomatch eq⟩
  | some x =>
    obtain ⟨p,on,ptr,key,r⟩ := GroupWinner.present_iff.mp h
    exact ⟨⟨on,p,ptr,r.high,r.finish,r.data,r.fit⟩,by rintro _ h; cases h; exact key⟩

theorem Reply.args (out : Reply D Z z b step f (c-bill) row v)
    (src : Source D A t t₁ t₂ s b target w)
    (h : Store D a P s A t b step (d::ds) c x z.mem j f) :
    ∃ p F, f ≤ F ∧ F ≤ f+step ∧ Guest.Clean F v.mem ∧
      Args D.c F b.width D.matrix target D.v j ds.length A t (p,row) v.mem ∧
      Invariant F b.width A t x v.mem := by
  obtain ⟨p,F,ptr,free,high,grow,room,cap,clean,data,fit⟩ := out.row
  have le : f ≤ F := by omega
  have prev := (previous h).keep (u:=v.mem) le le_rfl
    (fun i hi lt => out.prior _ (.inr hi) lt)
    (out.keep _ (by decide) (by decide)) (out.keep _ (by decide) (by decide))
    (out.keep _ (by decide) (by decide))
  have prior (i : ℕ) (hi : 265 ≤ i) (lt : i < D.p) : v.mem i = s.mem i :=
    (out.prior i (.inr hi) (lt.trans_le h.free)).trans (h.older i hi lt)
  have l := src.input.layout
  have hi := src.matrix
  have matrix := l.matrix.bound
  have ht := src.targetHigh
  have et := src.targetEnd
  have before := h.free
  have old := h.bank
  refine ⟨p,F,le,cap,clean,⟨⟨hi,ht,by omega,by omega,?_,?_,?_,?_,?_,?_,src.scoreX,src.scoreV⟩,
    ptr,⟨high,room,data,fit⟩,free,?_,?_,?_,?_⟩,prev⟩
  · exact (out.keep 165 (by decide) (by decide)).trans old.ambient
  · exact (out.keep 174 (by decide) (by decide)).trans old.savedRank
  · exact (out.keep 181 (by decide) (by decide)).trans old.matrix
  · exact (out.keep 182 (by decide) (by decide)).trans (h.target.trans src.targetWord)
  · intro i j
    have := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at this
    exact (prior _ (by omega) (by omega)).trans (src.matrixAt i j)
  · exact fun i => (prior _ (by omega) (by omega)).trans (src.targetData i)
  · exact (out.keep 178 (by decide) (by decide)).trans old.second
  · exact (out.keep 188 (by decide) (by decide)).trans old.savedDivisor
  · exact (out.keep 172 (by decide) (by decide)).trans old.index
  · exact (out.keep 186 (by decide) (by decide)).trans old.remaining

variable {old : ScoreFold.Reply n}

theorem update (out : Reply D Z z b step f (c-bill) row v)
    (h : Store D a P s A t b step (d::ds) c x z.mem j f)
    (post : Post D.c F b.width D.matrix target D.v j ds.length A t old (p,row) v.mem y.mem) :
    GroupBoot.Bank D a (j+1) F (c-bill) ds.length y.mem ∧ y.mem 182 = s.mem 182 := by
  have keep (i : ℕ) (lo : 165 ≤ i) (hi : i ≤ 188) (stable : i ≠ 172 ∧ i ≠ 173 ∧
      (i < 183 ∨ 186 < i)) : y.mem i = z.mem i :=
    (post.unchanged i (by omega) (by omega) stable.1 stable.2.1 stable.2.2).trans (out.keep i lo hi)
  have prev := h.bank
  have r := post.restored
  refine ⟨⟨r.cols,r.param,r.count,post.balance.trans out.credit,?_,?_,?_,?_,?_,?_,?_,r.index,
    r.frontier,?_,?_,?_,?_,?_,?_,?_,?_,r.remaining,?_,?_⟩,?_⟩
  all_goals rw [keep _ (by decide) (by decide) (by decide)]
  exacts [prev.ambient,prev.count,prev.sorted,prev.descriptors,prev.pairs,prev.mid,prev.diff,
    prev.savedRank,prev.coeff,prev.other,prev.shift,prev.second,prev.scored,prev.first,prev.matrix,
    prev.old,prev.savedDivisor,h.target]

theorem advance (r : Room D b step) (out : Reply D Z z b step f (c-bill) row v)
    (h : Store D a P s A t b step (d::ds) c x z.mem j f)
    (le : f ≤ F) (cap : F ≤ f+step) (clean : Guest.Clean F v.mem)
    (pin : v.mem 214 = (p:ℤ)) (prev : Invariant F b.width A t x v.mem)
    (post : Post D.c F b.width D.matrix target D.v j ds.length A t (GroupWinner.read n v.mem)
      (p,row) v.mem y.mem)
    (inv : Invariant F b.width A t (improve A t x (some row)) y.mem) :
    Store D a P s A t b step ds (c-bill) (improve A t x (some row)) y.mem (j+1) F := by
  obtain ⟨bank,tgt⟩ := update out h post
  have idx := h.offset
  rw [List.length_cons] at idx
  have room := h.cap
  have floor := post.data.room
  obtain ⟨val,k⟩ := actual (b:=b) inv
  refine ⟨h.accepted,by omega,?_,(Nat.sub_le ..).trans h.small,bank,tgt,val,?_,k,
    h.low.trans le,?_,?_,?_⟩
  · have cut := congrArg List.tail h.suffix
    simpa only [List.tail_cons,List.tail_drop] using cut
  · intro _
    obtain ⟨winner,chosen,which⟩ := post.source
    have cache := post.cache
    rw [chosen] at cache
    obtain ⟨_,ptr,_,_⟩ := cache
    rw [ptr,Int.toNat_natCast]
    rcases which with prior | rfl
    · obtain ⟨old,inc,_⟩ := prev
      rw [inc.read_eq] at prior
      subst old
      obtain ⟨on,ptr,_,_⟩ := inc
      have ok := h.owned ((out.keep 183 (by decide) (by decide)).symm.trans on)
      rw [← out.keep 184 (by decide) (by decide),ptr,Int.toNat_natCast] at ok
      exact ok
    · obtain ⟨p₀,_,eq,_,_,low,_⟩ := out.row
      have same := Int.natCast_inj.mp (eq.symm.trans pin)
      exact h.free.trans (low.trans_eq same)
  · rw [Nat.add_mul,one_mul];omega
  · intro i hi
    exact (GroupWinner.high post.frame i (by omega)).trans (clean i hi)
  · obtain ⟨orig,ticks,call,same⟩ := h.source
    have low := h.low
    have start := r.high.trans h.free
    refine ⟨orig,ticks,call,?_⟩
    intro i range
    have lt : i < f := by omega
    exact (GroupWinner.high post.frame i (by omega)).trans
      ((out.prior _ (by omega) lt).trans (same _ range))

#print axioms previous
#print axioms Reply.args
#print axioms advance
end CVPRelease.GroupVisit
