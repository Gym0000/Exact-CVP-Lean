import ExactCVP.ReleaseRouteKeysRAMEvents

/-!
# Closed RAM fixtures

Start every unassigned word in the arena at a negative sentinel. The
sentinel is wider than the data allowance of the small signed example.
Only addresses belonging to the caller are initialized positively.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

open Slots (Exact)
open CVP CVP.BinaryFiber CVP.IntegerAveraging

namespace Tests

def exampleTable (d m j u : ℕ) (X : Fin u → Vec (15*d+m)) (M : Maps (15*d) m)
    (R : Fin u → ℕ) : Table := ⟨d,m,j,u,X,M,R,300,400,470,490,520,540⟩

def sentinel : ℤ := -(2^200)-77

def data (a : Table) (p : ℕ) : ℤ :=
  if hx : 300 ≤ p ∧ (p-300)/a.n < a.u ∧ (p-300)%a.n < a.n then
    a.X ⟨_,hx.2.1⟩ ⟨_,hx.2.2⟩
  else if hm : 400 ≤ p ∧ (p-400)/a.m < 15*a.d ∧ (p-400)%a.m < a.m then
    (a.M ⟨_,hm.2.1⟩ ⟨_,hm.2.2⟩).val
  else if hr : 470 ≤ p ∧ p-470 < a.u then a.R ⟨_,hr.2⟩
  else if 560 ≤ p ∧ p-560 < a.u then (p-560 : ℕ)
  else sentinel

def contents (a : Table) (p : ℕ) : ℤ :=
  if 256 < p then data a p
  else if p = 100 then a.d
  else if p = 101 then a.m
  else if p = 102 then a.j
  else if p = 103 then a.u
  else if p = 104 then a.src
  else if p = 105 then a.mat
  else if p = 106 then a.paths
  else if p = 107 then a.tmp
  else if p = 108 then a.keys
  else if p = 109 then a.flags
  else if p = 201 then 560
  else if p = 204 then 3
  else if p = 207 then 580
  else if p = 209 then 600
  else if p = 221 then 620
  else sentinel

noncomputable def image (a : Table) : Mem :=
  Finsupp.onFinset (Finset.range 675) (fun p => if p < 675 then contents a p else 0)
    (by intro p hp; simp only [Finset.mem_range]; by_contra hn; simp [hn] at hp)

def window (a : Table) : Window := ⟨258,675,a.width,by decide⟩

structure Small (a : Table) : Prop where
  src : a.src = 300
  mat : a.mat = 400
  paths : a.paths = 470
  tmp : a.tmp = 490
  keys : a.keys = 520
  flags : a.flags = 540
  rows : a.u ≤ 10
  coeff : a.u*a.n ≤ 100
  entries : 15*a.d*a.m ≤ 70
  dim : a.n ≤ 30

variable {a : Table}

theorem Small.layout (h : Small a) : Layout a (window a) := by
  obtain ⟨src,mat,paths,tmp,keys,flags,rows,coeff,entries,dim⟩ := h
  have sep : Disjoint (targets a) (sources a) := by
    apply Finset.disjoint_left.mpr
    simp only [targets,sources,Finset.mem_union,mem_rg]
    omega
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    ?_,?_,?_,?_,?_,?_,sep,apart_disjoint (.inl (by omega)),apart_disjoint (.inl (by omega)),
    apart_disjoint (.inl (by omega)),le_rfl⟩ <;> simp only [window] <;> omega

theorem image_low (a : Table) (p : ℕ) (hp : p ≤ 256) : image a p = contents a p := by
  simp only [image,Finsupp.onFinset_apply,ite_eq_left (by omega : p < 675)]

private theorem image_high (a : Table) (p : ℕ) (hp : 256 < p) (hq : p < 675) :
    image a p = data a p := by
  simp only [image,Finsupp.onFinset_apply,ite_eq_left hq,contents,ite_eq_left hp]

private theorem index_eq {n u : ℕ} (b : ℕ) (i : Fin u) (j : Fin n) :
    (b+i.val*n+j.val-b)/n = i.val ∧ (b+i.val*n+j.val-b)%n = j.val := by
  rw [show b+i.val*n+j.val-b = j.val+n*i.val by rw [Nat.mul_comm n]; omega,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  exact ⟨rfl,rfl⟩

private theorem past {b n u p : ℕ} (h : b+u*n ≤ p) :
    ¬(b ≤ p ∧ (p-b)/n < u ∧ (p-b)%n < n) := by
  rintro ⟨_,lt,rem⟩
  have small := (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mp lt
  omega

theorem Small.input (h : Small a) : Input a (image a) := by
  obtain ⟨src,mat,paths,tmp,keys,flags,rows,coeff,entries,dim⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · constructor <;> rw [image_low _ _ (by decide)] <;> simp [contents]
  · intro i j
    have off := Edge.flat_bound i j
    unfold Table.n at coeff
    rw [src,image_high _ _ (by omega) (by omega)]
    obtain ⟨hi,hj⟩ := index_eq 300 i j
    unfold data
    rw [dite_eq_left (by exact ⟨by omega,hi.symm ▸ i.isLt,hj.symm ▸ j.isLt⟩)]
    exact congrArg₂ a.X (Fin.ext hi) (Fin.ext hj)
  · intro i j
    have off := Edge.flat_bound i j
    rw [mat,image_high _ _ (by omega) (by omega)]
    obtain ⟨hi,hj⟩ := index_eq 400 i j
    unfold data
    rw [dite_eq_right (past (by omega)),dite_eq_left (by exact ⟨by omega,hi.symm ▸ i.isLt,hj.symm ▸ j.isLt⟩)]
    exact congrArg₂ (fun r k => ((a.M r k).val : ℤ)) (Fin.ext hi) (Fin.ext hj)
  · intro i
    rw [paths,image_high _ _ (by omega) (by omega)]
    unfold data
    rw [dite_eq_right (past (by omega)),dite_eq_right (past (by omega)),dite_eq_left (by omega)]
    simp

/-- A test checks the columns and returned width in the same exact physical run. -/
def Check (a : Table) (keys flags : List ℤ) (bits ticks : ℕ) : Prop :=
  Exact (window a) text (image a) ticks (writes a) (fun v =>
    Result a v ∧ WordsAt v a.keys keys ∧ WordsAt v a.flags flags ∧ v 206 = (bits : ℤ))

theorem check {keys flags : List ℤ} {bits ticks : ℕ} (h : Small a)
    (key : List.ofFn (fun i => (a.key i : ℤ)) = keys)
    (side : List.ofFn (fun i => ((a.side i).toNat : ℤ)) = flags)
    (b : a.radixBits = bits) (k : a.clock = ticks) : Check a keys flags bits ticks := by
  subst keys flags bits ticks
  apply (table_exact h.layout h.input).mono Finset.Subset.rfl
  intro v _ r
  refine ⟨r,?_,?_,r.width⟩
  · intro i
    simpa [List.get_eq_getElem] using r.keysAt ⟨i.val,by simpa using i.isLt⟩
  · intro i
    simpa [List.get_eq_getElem] using r.flagsAt ⟨i.val,by simpa using i.isLt⟩

end Tests

end CVPRelease.RouteKeysRAM
