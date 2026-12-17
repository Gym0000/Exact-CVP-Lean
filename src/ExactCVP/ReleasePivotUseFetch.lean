import ExactCVP.ReleasePivotUseFill

/-!
# Signed row-major loads and conditional scalar results
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
local notation "widthOf" => LinftySVP.Algorithm.bits
local notation "Mem" => LinftySVP.Algorithm.Memory
open Edge (FitsTable TableAt)

/-- Compute a full row-major address and fetch the signed word there. -/
def fetch (d base stride row col : Fin 256) : Ops :=
  [.mul ⟨90,by decide⟩ row stride, .add ⟨90,by decide⟩ base ⟨90,by decide⟩,
   .add ⟨90,by decide⟩ ⟨90,by decide⟩ col, .load d ⟨90,by decide⟩]

variable {W : Window} {p m n : ℕ} {s : Mem}

theorem fetch_run (d base stride row col : Fin 256) (i : Fin m) (j : Fin n)
    (hb : base.val ≠ 90) (hc : col.val ≠ 90)
    (high : 257 < p) (top : p+m*n ≤ W.hi)
    (pb : s base.val = p) (pn : s stride.val = n)
    (ri : s row.val = i.val) (cj : s col.val = j.val)
    (hw : widthOf (s (addr p n i.val j.val)) ≤ (W.env 0).width) :
    Runs W (block (fetch d base stride row col)) s 4 {90,d.val}
      (fun u => u d.val = s (addr p n i.val j.val)) := by
  have bd := Edge.flat_bound i j
  have rows := Nat.le_mul_of_pos_right m (Nat.zero_lt_of_lt j.isLt)
  have cols := Nat.le_mul_of_pos_left n (Nat.zero_lt_of_lt i.isLt)
  have iw := address_word (w := W) (i := i.val) (by omega)
  have jw := address_word (w := W) (i := j.val) (by omega)
  have pw := address_word (w := W) (i := p) (by omega)
  have nw := address_word (w := W) (i := n) (by omega)
  simp at iw jw pw nw
  have mul := address_word (w := W) (i := i.val*n) (by omega)
  have rowW := address_word (w := W) (i := p+i.val*n) (by omega)
  have outW := address_word (w := W) (i := p+i.val*n+j.val) (by omega)
  simp only [Nat.cast_add,Nat.cast_mul] at mul rowW outW
  have eq : ((p : ℤ)+i.val*n+j.val).toNat = p+i.val*n+j.val := by
    rw [← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add,Int.toNat_natCast]
  have ne : p+i.val*n+j.val ≠ 90 := by omega
  unfold addr at hw
  have safe : safeBlock W (fetch d base stride row col) s := by
    simp [fetch,safeBlock,safeOp,Named.Op.lower,bank,
      LinftySVP.Algorithm.Structured.Op.instruction,LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,ri,cj,pn,pb,hb,hc,eq,ne]
    omega
  have wr : writesIn {90,d.val} (fetch d base stride row col) s := by
    simp [fetch,writesIn,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.writeAddress]
  apply Runs.block _ safe wr
  simp [fetch,evalBlock,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply,ri,cj,pn,pb,hb,hc,eq,ne,addr]

namespace Read

theorem branch {a b : Text} {E : Finset ℕ} {d t : ℕ} {v : ℤ}
    (r : Fin 256) (hw : widthOf (s r.val) ≤ (W.env 0).width)
    (room : ctl < W.hi) (ctrl : ctl ∈ E) (ne : d ≠ ctl)
    (yes : 0 < s r.val → Runs W a s t E (fun u => u d = v))
    (no : ¬0 < s r.val → Runs W b s t E (fun u => u d = v)) :
    Runs W (.ifPos r a b) s (t+3) E (fun u => u d = v) := by
  by_cases h : 0 < s r.val
  · obtain ⟨u,k,steps,hk,out,fr,pre⟩ := yes h
    have path := Build.Trace.ifPos (b := b) (r := r) h room hw ⟨steps,fr,pre⟩
    exact ⟨_,_,path.steps,by omega,out,path.frame,path.writes⟩
  · obtain ⟨u,k,steps,hk,out,fr,pre⟩ := no h
    have path := Build.Trace.ifNonpos (a := a) (r := r) h room hw ctrl ⟨steps,fr,pre⟩
    exact ⟨_,_,path.steps,by omega,by simpa [Finsupp.update_apply,ne] using out,path.frame,path.writes⟩

theorem widen {code : Text} {E F : Finset ℕ} {t l : ℕ} {post : Mem → Prop}
    (h : Runs W code s t E post) (sub : E ⊆ F) (le : t ≤ l) :
    Runs W code s l F post := h.mono sub le (fun _ _ x => x)

def column : Text :=
  .ifPos ⟨86,by decide⟩ (.atom (.sub ⟨88,by decide⟩ ⟨81,by decide⟩ ⟨78,by decide⟩))
    (.atom (.const ⟨88,by decide⟩ 0))

def readActive : Text := .seq column
  (.seq (.atom (.sub ⟨89,by decide⟩ ⟨84,by decide⟩ ⟨79,by decide⟩))
    (block (fetch ⟨80,by decide⟩ ⟨52,by decide⟩ ⟨50,by decide⟩ ⟨89,by decide⟩ ⟨88,by decide⟩)))

def diagonal : Text := .ifPos ⟨87,by decide⟩
  (.atom (.const ⟨80,by decide⟩ 0)) (.atom (.const ⟨80,by decide⟩ 1))

def select : Text := .ifPos ⟨82,by decide⟩
  (.ifPos ⟨83,by decide⟩
    (.ifPos ⟨84,by decide⟩ (.ifPos ⟨85,by decide⟩ readActive diagonal) diagonal)
    diagonal) diagonal

/-- The four guards test the two lower bounds and two strict upper bounds. -/
def tests : Ops :=
  [.add ⟨81,by decide⟩ ⟨201,by decide⟩ ⟨50,by decide⟩,
   .add ⟨82,by decide⟩ ⟨76,by decide⟩ ⟨79,by decide⟩,
   .sub ⟨82,by decide⟩ ⟨82,by decide⟩ ⟨201,by decide⟩,
   .add ⟨83,by decide⟩ ⟨78,by decide⟩ ⟨79,by decide⟩,
   .sub ⟨83,by decide⟩ ⟨83,by decide⟩ ⟨201,by decide⟩,
   .sub ⟨84,by decide⟩ ⟨81,by decide⟩ ⟨76,by decide⟩,
   .sub ⟨85,by decide⟩ ⟨81,by decide⟩ ⟨78,by decide⟩,
   .sub ⟨86,by decide⟩ ⟨78,by decide⟩ ⟨201,by decide⟩,
   .sub ⟨87,by decide⟩ ⟨76,by decide⟩ ⟨78,by decide⟩,
   .mul ⟨87,by decide⟩ ⟨87,by decide⟩ ⟨87,by decide⟩]

def code : Text := .seq (block tests) select

def cost := 10 + (9 + 3 + 3 + 3 + 3)

#print axioms code
#print axioms branch
#print axioms fetch_run
end Read
end CVPRelease.PivotUse
