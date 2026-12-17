import ExactCVP.ReleaseShiftBlockSetup

/-! # Complete returning contract and a data-independent budget -/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {W : Window} {m u : Memory} {src base N w : ℕ} {A B C : HighBits.Edge N}

/-- No arguments are embedded in the code, even the array addresses. -/
def text : Text := .seq normalizeText setupText

def program (pc : ℕ) : Program := fragment ctl (lowered text) pc

/-- Each square costs at most 39 instructions per entry. The fixed
overhead includes all three initializations and all failed loop tests. -/
def ticks (w N : ℕ) : ℕ := 117 * (N*N) + 33 * edgeWidth w N + 132

def writes (base N : ℕ) : Finset ℕ := normalizeWrites base N ∪ setupWrites

theorem mem_writes {r : ℕ} : r ∈ writes base N ↔
    (20 ≤ r ∧ r < 36) ∨ r = 211 ∨ r = 214 ∨ r = 218 ∨ r = 240 ∨ r = 249 ∨ r = 256 ∨
    (base ≤ r ∧ r < base+3*(N*N)) := by
  rw [writes, Finset.mem_union, mem_normalizeWrites, mem_setupWrites]
  omega

theorem writes_card (high : 256 < base) :
    (writes base N).card = 3*(N*N) + 22 := by
  let low := rg 20 16 ∪ ({211,214,218,240,249,256} : Finset ℕ)
  have eq : writes base N = low ∪ rg base (3*(N*N)) := by
    ext r
    simp only [mem_writes, low, Finset.mem_union, mem_rg, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  have free : Disjoint low (rg base (3*(N*N))) := by
    apply Finset.disjoint_left.mpr
    intro r hr h
    simp only [low, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton] at hr h
    omega
  rw [eq, Finset.card_union_of_disjoint free, show low.card = 22 by unfold low; decide]
  simp [rg, Nat.add_comm]

theorem clean : coinFree (lowered text) = true := rfl

/-- All caller-visible outputs. The saved maximum in 35 is also retained. -/
structure Result (src base w : ℕ) (A B C : HighBits.Edge N) (m : Memory) : Prop where
  regs : Registers src base N m
  source : BlockABI.SignedAt m src A B C
  encoded : BlockABI.Encoded m base (encode A B C)
  peak : m 35 = (highest (encode A B C) : ℤ)
  outputs : Outputs N (height (encode A B C)) m
  heightBound : height (encode A B C) ≤ edgeWidth w N

theorem Registers.keep (h : Registers src base N m) (high : 256 < base)
    (fr : SameOutside (writes base N) m u) : Registers src base N u :=
  ⟨(fr 210 (by rw [mem_writes]; omega)).trans h.dim,
   (fr 254 (by rw [mem_writes]; omega)).trans h.srcPtr,
   (fr 212 (by rw [mem_writes]; omega)).trans h.basePtr⟩

theorem keep_setup (high : 256 < src) (fr : SameOutside setupWrites m u)
    (h : BlockABI.SignedAt m src A B C) : BlockABI.SignedAt u src A B C := by
  refine ⟨?_,?_,?_⟩ <;> intro i j
  · exact (fr _ (by rw [mem_setupWrites]; omega)).trans (h.1 i j)
  · exact (fr _ (by rw [mem_setupWrites]; omega)).trans (h.2.1 i j)
  · exact (fr _ (by rw [mem_setupWrites]; omega)).trans (h.2.2 i j)

theorem Layout.preserve (l : Layout W src base N) (fr : SameOutside (writes base N) m u)
    (h : BlockABI.SignedAt m src A B C) : BlockABI.SignedAt u src A B C := by
  have same (r : ℕ) (hr : r ∈ rg src (3*(N*N))) : u r = m r := by
    have no := Finset.disjoint_left.mp l.free hr
    rw [mem_rg] at hr no
    have := l.srcHigh
    exact fr _ (by rw [mem_writes]; omega)
  exact signed_frame h same

/-- The run retains width witnesses for each dynamic operand. -/
theorem shift_checked (pos : 0 < N) (l : Layout W src base N) (r : Registers src base N m)
    (input : BlockABI.SignedAt m src A B C)
    (fa : Edge.FitsTable w A) (fb : Edge.FitsTable w B) (fc : Edge.FitsTable w C)
    (wide : width w N ≤ (W.env 0).width) :
    Checked W text m (ticks w N) (writes base N) (Result src base w A B C) := by
  have b : Budget W w N := ⟨l.pairs.1.src.room,wide⟩
  have core := normalize_checked pos l r input fa fb fc (by have := b.spare; omega)
  obtain ⟨s,k,path,hk,norm,fr,pre,reads⟩ := core
  have nval := (fr 210 (by rw [mem_normalizeWrites]; have := l.baseHigh; omega)).trans r.dim
  obtain ⟨u,j,tail,hj,out,ft,post,reads'⟩ := setup_checked b nval norm.peak norm.small
  have full := frame_union_trans fr ft
  refine ⟨u,k+j,path.seq tail,?_,?_,full,prefixIn_seq path pre post,ReadsIn.seq path reads reads'⟩
  · have := setup_rate norm.small
    rw [normalize_rate] at hk
    unfold ticks
    omega
  · exact ⟨r.keep l.baseHigh full, l.preserve full input,
      keep_setup l.baseHigh ft norm.encoded,
      (ft 35 (by rw [mem_setupWrites]; omega)).trans norm.peak, out, height_le norm.small⟩

/-- The main library theorem. Only the three pointer/dimension words
and the signed input tables constrain the initial memory. -/
theorem shift_run (pos : 0 < N) (l : Layout W src base N) (r : Registers src base N m)
    (input : BlockABI.SignedAt m src A B C)
    (fa : Edge.FitsTable w A) (fb : Edge.FitsTable w B) (fc : Edge.FitsTable w C)
    (wide : width w N ≤ (W.env 0).width) :
    Runs W text m (ticks w N) (writes base N) (Result src base w A B C) :=
  (shift_checked pos l r input fa fb fc wide).runs

/-- A caller can use the exact memory views without separately naming
any mathematical edge function. -/
theorem shift_from_memory (pos : 0 < N) (l : Layout W src base N)
    (r : Registers src base N m) (fit : Edge.RegionFits m src (3*(N*N)) w)
    (wide : width w N ≤ (W.env 0).width) :
    Runs W text m (ticks w N) (writes base N) (Result src base w
      (Edge.tableView m src N N) (Edge.tableView m (src+N*N) N N)
      (Edge.tableView m (src+N*N+N*N) N N)) := by
  have part (p : ℕ) (low : src ≤ p) (hi : p+N*N ≤ src+3*(N*N)) :
      Edge.RegionFits m p (N*N) w := by
    intro k hk
    have e : p+k = src+(p+k-src) := by omega
    rw [e]
    exact fit _ (by omega)
  exact shift_run pos l r ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    (part src le_rfl (by omega)).rows (part (src+N*N) (by omega) (by omega)).rows
    (part (src+N*N+N*N) (by omega) (by omega)).rows wide

#print axioms text
#print axioms program
#print axioms ticks
#print axioms shift_run
#print axioms shift_from_memory

end CVPRelease.ShiftBlock
