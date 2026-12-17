import ExactCVP.ReleaseAppendRootsReader

/-! # Loading the next source from a read-only descriptor -/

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

open PeelRAM (answer firstFree)

def description (a : Source) (B : ℕ) : List ℤ :=
  [a.d,a.m,a.j,a.u,a.src,a.mat,a.paths,a.p,a.N,B]

def prepWrites : Finset ℕ := {20,21} ∪ fieldWrites fields

variable {W : Window} {a : Source} {B base left p q : ℕ} {m v : Mem}
  {xs : List (Vec a.n)}

theorem prep_low (hit : q ∈ prepWrites) : q ≤ 116 := by
  simp only [prepWrites,fieldWrites,fields,List.map_cons,List.map_nil,List.toFinset_cons,
    List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.notMem_empty,or_false] at hit
  omega

theorem description_fit (valid : Valid a) (ok : PeelRAM.Enough W a B)
    (x : ℤ) (hx : x ∈ description a B) : mag x ≤ (W.env 0).width := by
  have p := (PeelRAM.ptr_le a B).trans ok.last
  have n := (bounds a B).2.2.2.trans ok.last
  have quota : B ≤ W.hi := by
    have last := ok.last
    rw [PeelRAM.free_eq,Nat.mul_add B] at last
    omega
  have xend := valid.srcEnd
  have mend := valid.matEnd
  have rend := valid.pathsEnd
  have nj : mag (a.j : ℤ) ≤ (W.env 0).width := ok.level
  have ng : mag (a.N : ℤ) ≤ (W.env 0).width := by
    apply data_word
    have w := ok.wide
    unfold PeelRAM.width at w
    exact (Nat.size_le_size (show a.N ≤ 2*a.N by omega)).trans (by omega)
  unfold Source.n at n
  simp only [description,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact nj | exact ng | exact address_word (by omega)

theorem header (desc : WordsAt m p (description a B))
    (read : ∀ i : Fin fields.length, v (fields.get i).val = m (p+i.val))
    (res : LayerJoin.Resident a.table v) : PeelRAM.Entry a B v := by
  have field (i : Fin 10) : v (fields.get i).val = (description a B).get i :=
    (read i).trans (desc i)
  exact ⟨⟨field 0,field 1,field 2,field 3,field 4,field 5,field 6,field 7,field 8,res⟩,field 9⟩

theorem prepare_exact (valid : Valid a) (ok : PeelRAM.Enough W a B)
    (c : Controller base (left+1) xs m) (before : base ≤ a.p)
    (high : 256 < p) (pos : p+10*(left+1) = base)
    (desc : WordsAt m p (description a B)) (res : LayerJoin.Resident a.table m) :
    ∃ v, ExactRun W prepare m v 24 prepWrites ∧ PeelRAM.Entry a B v ∧
      Controller base (left+1) xs v := by
  have limit := before.trans ((PeelRAM.ptr_le a B).trans ok.last)
  obtain ⟨u,start,one,ptr⟩ := locate_exact high pos limit c.ptr c.remaining
  have desc' : WordsAt u p (description a B) := by
    intro i
    exact (start.frame _ (by rw [Finset.mem_insert,Finset.mem_singleton]; omega)).trans (desc i)
  have fit (i : ℕ) (hi : i < fields.length) : mag (u (p+i)) ≤ (W.env 0).width := by
    rw [desc' ⟨i,hi⟩]
    exact description_fit valid ok _ (List.get_mem ..)
  have regs : ∀ r ∈ fields, 100 ≤ r.val := by
    simp [fields]
  have endPtr : p+fields.length ≤ W.hi := by change p+10 ≤ W.hi; omega
  obtain ⟨v,get,loaded⟩ := reader_exact fields regs (by decide) high endPtr one ptr fit
  have path := LayerJoin.append start get
  have same (q : ℕ) (hq : 116 < q) : v q = m q :=
    path.frame q (fun hit => hq.not_ge (prep_low hit))
  have hi := c.high
  exact ⟨v,path,header desc' loaded (PeelRAM.resident_keep valid res (fun q l => same q (by omega))),
    c.keep (fun q l _ => same q l) (fun q l _ => same q (by omega))⟩

#print axioms prep_low
#print axioms description
#print axioms description_fit
#print axioms header
#print axioms prepare_exact

end Forest
end CVPRelease.AppendRoots
