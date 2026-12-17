import ExactCVP.ReleaseGroupBoot

/-! # A draw-independent fee for the accepted balance transfer -/
namespace CVPRelease.GroupBoot
open LinftySVP.Algorithm (Program State Memory bits)
open CVPRelease.GroupGate (Data Outcome Layout)
open FlagImage (Local)

variable {m n j f b i w k : ℕ} {D : Data m n} {a : D.Draw}
    {P : Program} {s v z : State} {u : Memory}

def width (D : Data m n) := D.addrWidth 0 + GroupCredit.width D.c n + m
def fee (D : Data m n) := Transfers.price links (width D)

theorem last (l : Layout D) (ok : D.Pass a) : (D.plan a).next.size ≤ width D := by
  have upper := l.address a 0 0
  have bound : (D.plan a).next ≤ max (D.window a 0).hi 0 := by
    change _ ≤ max (if D.Pass a then max (D.plan a).next D.v else 257) 0
    rw [ite_eq_left ok]
    exact (le_max_left ..).trans (le_max_left ..)
  exact ((Nat.size_le_size bound).trans upper).trans
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

theorem bases (l : Layout D) (ok : D.Pass a) :
    let R := D.plan a
    R.sorted.size ≤ width D ∧ R.desc.size ≤ width D ∧
    R.left.mid.size ≤ width D ∧ R.left.delta.size ≤ width D ∧
    R.right.out.size ≤ width D ∧ D.base.size ≤ width D := by
  intro R
  have step {x : ℕ} (small : x ≤ (D.plan a).next) : x.size ≤ width D :=
    (Nat.size_le_size small).trans (last l ok)
  refine ⟨step ?_,step ?_,step ?_,step ?_,step ?_,step ?_⟩ <;>
    simp only [R,Data.plan,GroupBuild.plan,Data.src,Data.sources] <;> omega

theorem bounded (l : Layout D) (o : Outcome D P s a v k) (ok : D.Pass a) :
    Transfers.bounded links (width D) v.mem := by
  have p := o.frame.resident.ports
  have core := o.output.built ok
  obtain ⟨sort,desc,_,r,pairs,mid,diff,_⟩ := core.tables ⟨0,0,0⟩
  have delta : v.mem 251 = ((D.Q-D.total a:ℕ):ℤ) :=
    o.output.balance.trans (Int.ofNat_sub ok).symm
  obtain ⟨hsort,hdesc,hmid,hdiff,hscored,hbase⟩ := bases l ok
  have hp := (Nat.size_le_size D.past.le).trans hbase
  have prior {i j : ℕ} (h : GroupBuild.Below D.p i j) : i.size ≤ width D :=
    (Nat.size_le_size ((Nat.le_add_right ..).trans h.bound)).trans hp
  have hrows := prior l.rows
  have hother := prior l.other
  have hshift := prior l.shift
  have hmat := prior l.matrix
  have enough : GroupCredit.width D.c n ≤ width D :=
    (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have small {i : ℕ} (h : i ≤ D.Q) : i.size ≤ width D :=
    (GroupCredit.bound h).trans enough
  have hb := small (Nat.sub_le D.Q (D.total a))
  have total : D.u + D.v + D.K a ≤ D.Q := ok
  have huv := Nat.le_of_add_right_le total
  have hu := small (Nat.le_of_add_right_le huv)
  have hv := small (Nat.le_of_add_left_le huv)
  have he := small ((D.size a ok).le.trans (D.fits a ok))
  have hgr := (Nat.size_le_size (GroupBuild.groups_le D.xs.get (D.ids a))).trans he
  have hf := last l ok
  have hn : n.size ≤ width D := (Setup.size_self n).trans
    ((show n ≤ GroupCredit.width D.c n from (Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans enough)
  have hh : D.c.h.size ≤ width D :=
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans enough
  have hm : m.size ≤ width D := (Setup.size_self m).trans (Nat.le_add_left ..)
  have read121 : bits (v.mem 121) ≤ width D := by rw [p.rank]; exact hn
  have read124 : bits (v.mem 124) ≤ width D := by rw [p.h]; exact hh
  have read123 : bits (v.mem 123) ≤ width D := by rw [p.countY]; exact hv
  have read251 : bits (v.mem 251) ≤ width D := by rw [delta]; exact hb
  have read120 : bits (v.mem 120) ≤ width D := by rw [p.num]; exact hm
  have read221 : bits (v.mem 221) ≤ width D := by rw [r]; exact he
  have read201 : bits (v.mem 201) ≤ width D := by rw [sort]; exact hsort
  have read204 : bits (v.mem 204) ≤ width D := by rw [desc]; exact hdesc
  have read224 : bits (v.mem 224) ≤ width D := by rw [pairs]; exact hbase
  have read229 : bits (v.mem 229) ≤ width D := by rw [mid]; exact hmid
  have read230 : bits (v.mem 230) ≤ width D := by rw [diff]; exact hdiff
  have read249 : bits (v.mem 249) ≤ width D := by rw [core.next]; exact hf
  have read129 : bits (v.mem 129) ≤ width D := by rw [p.rows]; exact hrows
  have read130 : bits (v.mem 130) ≤ width D := by rw [p.other]; exact hother
  have read131 : bits (v.mem 131) ≤ width D := by rw [p.shift]; exact hshift
  have read219 : bits (v.mem 219) ≤ width D := by rw [core.other.input.args.out]; exact hscored
  have read122 : bits (v.mem 122) ≤ width D := by rw [p.count]; exact hu
  have read126 : bits (v.mem 126) ≤ width D := by rw [p.matrix]; exact hmat
  have read22 : bits (v.mem 22) ≤ width D := by rw [core.words.1]; exact hgr
  have read104 : bits (v.mem 104) ≤ width D := by rw [o.frame.worker.base]; exact hp
  simp only [Transfers.bounded,links,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  exact ⟨read121,read124,read123,read251,read120,read221,
    read201,read204,read224,read229,read230,Nat.zero_le _,
    read249,read121,read129,read130,read131,read123,
    read219,read122,read126,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
    read22,read104,read124⟩

theorem execute (l : Layout D) (o : Outcome D P s a v k) (ok : D.Pass a)
    (here : Guest.Placed P v.pc (code v.pc)) :
    ∃ z, Local P v z (fee D) ∧ z.pc = v.pc+28 ∧ Initial D a z.mem ∧
      z.mem 182 = s.mem 182 ∧ (∀ i, 199 < i → z.mem i = v.mem i) := by
  obtain ⟨z,r,mv,copied⟩ := Transfers.execute valid (bounded l o ok) o.live here
  exact ⟨z,mv,r.next,load o ok copied,(r.frame 182 target).trans (o.frame.saved _ (by decide)
    (by decide)),fun i hi => r.frame _ (high hi)⟩

#print axioms last
#print axioms bounded
#print axioms execute
end CVPRelease.GroupBoot
