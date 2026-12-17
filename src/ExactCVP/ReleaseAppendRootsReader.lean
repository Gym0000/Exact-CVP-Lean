import ExactCVP.ReleaseAppendRootsLink

/-!
# Optional caller for repeated trees

One descriptor consists of the ten input words for a peel, in register
order. Descriptors occupy consecutive high cells immediately before the
output base. Register 119 therefore also determines the next descriptor
address. This caller uses the same 964 instructions at every visit.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.AppendRoots
open CVP.IntegerAveraging
open LayerInit (Source Valid)
open EmitPairs (Trace forward)
open Edge (Log ExactRun loopLog)
open Chunks (Access blockLog indirect)

namespace Forest

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

def fields : List (Fin 256) :=
  [r[100],r[101],r[102],r[103],r[104],r[105],r[106],r[113],r[114],r[116]]

def locate : Ops :=
  [.const r[20] 10,.mul r[21] r[119] r[20],.sub r[21] r[118] r[21],.const r[20] 1]

def fetch (r : Fin 256) : Ops := [.load r r[21],.add r[21] r[21] r[20]]

def reader (rs : List (Fin 256)) : Text :=
  rs.foldr (fun r t => .seq (block (fetch r)) t) .skip

def prepare : Text := .seq (block locate) (reader fields)
def body : Text := .seq prepare combined
def loop : Text := .whilePos r[119] body
def image (pc : ℕ) : Image := fragment ctl (lowered loop) pc

theorem clean : coinFree (lowered loop) = true :=
  coinFree_seq (a := prepare) rfl combined_clean

theorem size : (lowered loop).size = 993 := rfl
theorem length (pc : ℕ) : (image pc).length = 993 := by
  rw [image,LinftySVP.Algorithm.Structured.fragment_length,size]

theorem site {P : Image} {pc : ℕ} (h : At P pc (image pc)) :
    P[pc]? = some (.jmpPos 119 (pc+3)) ∧
    At P (pc+3) (LayerInit.code prepare (pc+3)) ∧
    At P (pc+27) (combinedCode (pc+27)) ∧
    At P (pc+991) [.const ctl 1,.jmpPos ctl pc] := by
  have atLoop : At P pc (fragment ctl (.whilePos 119 (lowered body)) pc) := h
  obtain ⟨test,_,pos,back⟩ := atLoop.whileParts
  exact ⟨test,pos.first,pos.second,back⟩

variable {W : Window} {m v : Mem} {p base remaining : ℕ}

def fieldWrites (rs : List (Fin 256)) : Finset ℕ := insert 21 (rs.map Fin.val).toFinset

theorem locate_exact (high : 256 < p) (eq : p+10*remaining = base) (limit : base ≤ W.hi)
    (ptr : m 118 = (base : ℤ)) (count : m 119 = (remaining : ℤ)) :
    ∃ v, ExactRun W (block locate) m v 4 {20,21} ∧ v 20 = 1 ∧ v 21 = (p : ℤ) := by
  have wi : mag 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have ten : mag 10 ≤ (W.env 0).width := address_word (i := 10) (by omega)
  have wx : mag ((remaining : ℤ)*10) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := remaining*10) (by omega)
  have safe : safeBlock W locate m := by
    simp [locate,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,operands,
      Finsupp.update_apply,ptr,count,ten,wi,wx,Middle.addrWidth limit,
      Middle.addrWidth (w := W) (show remaining ≤ W.hi by omega)]
    omega
  have put : writesIn {20,21} locate m := by
    simp [locate,writesIn,Named.Op.lower,writeAddress]
  refine ⟨_,ExactRun.ofBlock locate safe put,?_,?_⟩ <;>
    simp [locate,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,ptr,count]
  omega

theorem fetch_exact (r : Fin 256) (reg : 100 ≤ r.val) (high : 256 < p) (limit : p < W.hi)
    (one : m 20 = 1) (next : m 21 = (p : ℤ)) (fit : mag (m p) ≤ (W.env 0).width) :
    ∃ v, ExactRun W (block (fetch r)) m v 2 {r.val,21} ∧ v 20 = 1 ∧
      v 21 = ((p+1 : ℕ) : ℤ) ∧ v r.val = m p := by
  have i : 20 ≠ r.val := by omega
  have j : 21 ≠ r.val := by omega
  have wi : mag 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W (fetch r) m := by
    simp [fetch,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,operands,
      Finsupp.update_apply,one,next,fit,i,j,wi,Middle.addrWidth limit.le]
    omega
  have put : writesIn {r.val,21} (fetch r) m := by
    simp [fetch,writesIn,Named.Op.lower,writeAddress]
  refine ⟨_,ExactRun.ofBlock (fetch r) safe put,?_,?_,?_⟩ <;>
    simp [fetch,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,one,next,i,j,j.symm]

theorem reader_exact (rs : List (Fin 256)) (regs : ∀ r ∈ rs, 100 ≤ r.val)
    (distinct : (rs.map Fin.val).Nodup) (high : 256 < p) (limit : p+rs.length ≤ W.hi)
    (one : m 20 = 1) (next : m 21 = (p : ℤ))
    (fit : ∀ i < rs.length, mag (m (p+i)) ≤ (W.env 0).width) :
    ∃ v, ExactRun W (reader rs) m v (2*rs.length) (fieldWrites rs) ∧
      ∀ i : Fin rs.length, v (rs.get i).val = m (p+i.val) := by
  induction rs generalizing m p with
  | nil => exact ⟨m,⟨Steps.skip W m,SameOutside.refl _ _,prefixIn_skip m _⟩,fun i => Fin.elim0 i⟩
  | cons r rs ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    have reg := regs r List.mem_cons_self
    rw [List.length_cons] at limit
    obtain ⟨u,first,unit,ptr,got⟩ := fetch_exact r reg high (by omega : p < W.hi)
      one next (fit 0 (by simp))
    have same (i : ℕ) : u (p+1+i) = m (p+(i+1)) := by
      rw [first.frame _ (by rw [Finset.mem_insert,Finset.mem_singleton]; omega)]
      congr 1
      omega
    obtain ⟨v,rest,tail⟩ := ih (m := u) (p := p+1)
      (fun a h => regs a (List.mem_cons_of_mem _ h)) distinct.2 (by omega) (by omega)
      unit ptr (fun i hi => by rw [same]; exact fit _ (by simp; omega))
    have sub : ({r.val,21} : Finset ℕ) ∪ fieldWrites rs ⊆ fieldWrites (r::rs) := by
      intro q h
      simp only [fieldWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        List.map_cons,List.toFinset_cons] at h ⊢
      tauto
    rw [show 2*(r::rs).length = 2+2*rs.length by simp; omega]
    refine ⟨v,(LayerJoin.append first rest).enlarge sub,?_⟩
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · have free : r.val ∉ fieldWrites rs := by
        simp [fieldWrites,show r.val ≠ 21 by omega,distinct.1]
      exact (rest.frame _ free).trans got
    · exact (tail k).trans (same k.val)

#print axioms clean
#print axioms size
#print axioms length
#print axioms fields
#print axioms locate
#print axioms fetch
#print axioms reader
#print axioms prepare
#print axioms body
#print axioms loop
#print axioms image
#print axioms site
#print axioms locate_exact
#print axioms fetch_exact
#print axioms reader_exact

end Forest
end CVPRelease.AppendRoots
