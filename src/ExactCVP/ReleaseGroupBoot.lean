import ExactCVP.ReleaseGroupGate
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseGroupCredit

/-! # Entering the online traversal from a real accepted hash join -/
namespace CVPRelease.GroupBoot
open LinftySVP.Algorithm (Program State Memory bits)
open CVPRelease.GroupGate (Data Outcome Layout)
open Transfers (Link loaded)
open FlagImage (Local)

def links : List Link :=
  [(⟨132,by decide⟩,⟨121,by decide⟩),(⟨133,by decide⟩,⟨124,by decide⟩),(⟨134,by decide⟩,⟨123,by decide⟩),(⟨135,by decide⟩,⟨251,by decide⟩),(⟨165,by decide⟩,⟨120,by decide⟩),(⟨166,by decide⟩,⟨221,by decide⟩),
   (⟨167,by decide⟩,⟨201,by decide⟩),(⟨168,by decide⟩,⟨204,by decide⟩),(⟨169,by decide⟩,⟨224,by decide⟩),(⟨170,by decide⟩,⟨229,by decide⟩),(⟨171,by decide⟩,⟨230,by decide⟩),(⟨172,by decide⟩,⟨20,by decide⟩),
   (⟨173,by decide⟩,⟨249,by decide⟩),(⟨174,by decide⟩,⟨121,by decide⟩),(⟨175,by decide⟩,⟨129,by decide⟩),(⟨176,by decide⟩,⟨130,by decide⟩),(⟨177,by decide⟩,⟨131,by decide⟩),(⟨178,by decide⟩,⟨123,by decide⟩),
   (⟨179,by decide⟩,⟨219,by decide⟩),(⟨180,by decide⟩,⟨122,by decide⟩),(⟨181,by decide⟩,⟨126,by decide⟩),(⟨183,by decide⟩,⟨20,by decide⟩),(⟨184,by decide⟩,⟨20,by decide⟩),(⟨185,by decide⟩,⟨20,by decide⟩),
   (⟨186,by decide⟩,⟨22,by decide⟩),(⟨187,by decide⟩,⟨104,by decide⟩),(⟨188,by decide⟩,⟨124,by decide⟩)]

def code := Transfers.program links

theorem length (pc : ℕ) : (code pc).length = 28 :=
  (Transfers.length links pc).trans rfl

theorem valid : Transfers.valid links := by
  simp [Transfers.valid,links,Transfers.src,Transfers.dest,List.nodup_cons]

variable {m n j f b i w k : ℕ} {D : Data m n} {a : D.Draw}
    {P : Program} {s v z : State} {u : Memory}

/-- The target used for scoring is a distinct caller word 182. It survives
both phases. The two targets for the block tables can occur in either order. -/
structure Bank (D : Data m n) (a : D.Draw) (j f b i : ℕ) (u : Memory) : Prop where
  rank : u 132 = (n:ℤ)
  divisor : u 133 = (D.c.h:ℤ)
  otherCount : u 134 = (D.v:ℤ)
  credit : u 135 = (b:ℤ)
  ambient : u 165 = (m:ℤ)
  count : u 166 = (D.e a:ℤ)
  sorted : u 167 = ((D.plan a).sorted:ℤ)
  descriptors : u 168 = ((D.plan a).desc:ℤ)
  pairs : u 169 = (D.base:ℤ)
  mid : u 170 = ((D.plan a).left.mid:ℤ)
  diff : u 171 = ((D.plan a).left.delta:ℤ)
  index : u 172 = (j:ℤ)
  free : u 173 = (f:ℤ)
  savedRank : u 174 = (n:ℤ)
  coeff : u 175 = (D.rows:ℤ)
  other : u 176 = (D.other:ℤ)
  shift : u 177 = (D.offset:ℤ)
  second : u 178 = (D.v:ℤ)
  scored : u 179 = ((D.plan a).right.out:ℤ)
  first : u 180 = (D.u:ℤ)
  matrix : u 181 = (D.matrix:ℤ)
  remaining : u 186 = (i:ℤ)
  old : u 187 = (D.p:ℤ)
  savedDivisor : u 188 = (D.c.h:ℤ)

structure Initial (D : Data m n) (a : D.Draw) (u : Memory) : Prop where
  bank : Bank D a 0 (D.plan a).next (D.Q-D.total a) (D.groups a) u
  flag : u 183 = 0
  row : u 184 = 0
  score : u 185 = 0

theorem load (o : Outcome D P s a v k) (ok : D.Pass a) (copy : loaded links v.mem u) :
    Initial D a u := by
  have p := o.frame.resident.ports
  have core := o.output.built ok
  obtain ⟨sort,desc,_,r,pairs,mid,diff,_⟩ := core.tables ⟨0,0,0⟩
  have delta : v.mem 251 = ((D.Q-D.total a:ℕ):ℤ) :=
    o.output.balance.trans (Int.ofNat_sub ok).symm
  have t132 : u 132 = v.mem 121 := copy (⟨132,by decide⟩,⟨121,by decide⟩) (by decide)
  have t133 : u 133 = v.mem 124 := copy (⟨133,by decide⟩,⟨124,by decide⟩) (by decide)
  have t134 : u 134 = v.mem 123 := copy (⟨134,by decide⟩,⟨123,by decide⟩) (by decide)
  have t135 : u 135 = v.mem 251 := copy (⟨135,by decide⟩,⟨251,by decide⟩) (by decide)
  have t165 : u 165 = v.mem 120 := copy (⟨165,by decide⟩,⟨120,by decide⟩) (by decide)
  have t166 : u 166 = v.mem 221 := copy (⟨166,by decide⟩,⟨221,by decide⟩) (by decide)
  have t167 : u 167 = v.mem 201 := copy (⟨167,by decide⟩,⟨201,by decide⟩) (by decide)
  have t168 : u 168 = v.mem 204 := copy (⟨168,by decide⟩,⟨204,by decide⟩) (by decide)
  have t169 : u 169 = v.mem 224 := copy (⟨169,by decide⟩,⟨224,by decide⟩) (by decide)
  have t170 : u 170 = v.mem 229 := copy (⟨170,by decide⟩,⟨229,by decide⟩) (by decide)
  have t171 : u 171 = v.mem 230 := copy (⟨171,by decide⟩,⟨230,by decide⟩) (by decide)
  have t172 : u 172 = 0 := copy (⟨172,by decide⟩,⟨20,by decide⟩) (by decide)
  have t173 : u 173 = v.mem 249 := copy (⟨173,by decide⟩,⟨249,by decide⟩) (by decide)
  have t174 : u 174 = v.mem 121 := copy (⟨174,by decide⟩,⟨121,by decide⟩) (by decide)
  have t175 : u 175 = v.mem 129 := copy (⟨175,by decide⟩,⟨129,by decide⟩) (by decide)
  have t176 : u 176 = v.mem 130 := copy (⟨176,by decide⟩,⟨130,by decide⟩) (by decide)
  have t177 : u 177 = v.mem 131 := copy (⟨177,by decide⟩,⟨131,by decide⟩) (by decide)
  have t178 : u 178 = v.mem 123 := copy (⟨178,by decide⟩,⟨123,by decide⟩) (by decide)
  have t179 : u 179 = v.mem 219 := copy (⟨179,by decide⟩,⟨219,by decide⟩) (by decide)
  have t180 : u 180 = v.mem 122 := copy (⟨180,by decide⟩,⟨122,by decide⟩) (by decide)
  have t181 : u 181 = v.mem 126 := copy (⟨181,by decide⟩,⟨126,by decide⟩) (by decide)
  have t183 : u 183 = 0 := copy (⟨183,by decide⟩,⟨20,by decide⟩) (by decide)
  have t184 : u 184 = 0 := copy (⟨184,by decide⟩,⟨20,by decide⟩) (by decide)
  have t185 : u 185 = 0 := copy (⟨185,by decide⟩,⟨20,by decide⟩) (by decide)
  have t186 : u 186 = v.mem 22 := copy (⟨186,by decide⟩,⟨22,by decide⟩) (by decide)
  have t187 : u 187 = v.mem 104 := copy (⟨187,by decide⟩,⟨104,by decide⟩) (by decide)
  have t188 : u 188 = v.mem 124 := copy (⟨188,by decide⟩,⟨124,by decide⟩) (by decide)
  exact ⟨⟨t132.trans p.rank,t133.trans p.h,t134.trans p.countY,
    t135.trans delta,t165.trans p.num,t166.trans r,
    t167.trans sort,t168.trans desc,t169.trans pairs,
    t170.trans mid,t171.trans diff,t172,
    t173.trans core.next,t174.trans p.rank,t175.trans p.rows,
    t176.trans p.other,t177.trans p.shift,t178.trans p.countY,
    t179.trans core.other.input.args.out,t180.trans p.count,t181.trans p.matrix,
    t186.trans core.words.1,t187.trans o.frame.worker.base,t188.trans p.h⟩,t183,t184,t185⟩

theorem high (c : 199 < i) : i ∉ Transfers.touched links := by
  simp only [Transfers.touched,Transfers.writes,Finset.mem_insert,List.mem_toFinset]
  intro hit
  rcases hit with rfl | hit
  · omega
  have h : ∀ a ∈ links.map Transfers.dest, a ≤ 199 := by unfold links; decide
  exact (not_le_of_gt c) (h i hit)

theorem target : 182 ∉ Transfers.touched links := by decide

#print axioms code
#print axioms load
end CVPRelease.GroupBoot
