import ExactCVP.ReleaseLabelMaterialProducts

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open RSA.Machine.Primitives (coinFree)

variable {W : Window} {s z : Memory} {u r m n w : ℕ} {b : Bases}
  {A : IntTable u n} {h : Fin n → ℤ} {ids : Pairs r u}
  {C : Twice.Cleared m n}

variable {P : Program} {t : State} {L : ℕ}

def materialText : Text := .seq gatherText productText
def materialProgram (pc : ℕ) : Program := fragment ctl (lowered materialText) pc
def ticks (r m n : ℕ) := gatherTicks r n + productTicks r m n
def writes (b : Bases) (r m n : ℕ) := gatherWrites b r n ∪ productWrites b r m

theorem material_clean : coinFree (lowered materialText) = true := rfl
theorem material_size : (lowered materialText).size = 146 := rfl
theorem length (pc : ℕ) : (materialProgram pc).length = 146 := by
  rw [materialProgram, LinftySVP.Algorithm.Structured.fragment_length, material_size]

theorem rate (r m n : ℕ) :
    ticks r m n = 10+r*(m*(20*n+42)+21*n+61) ∧
    ticks r m n ≤ 10+61*r*(m+1)*(n+1) := by
  rw [ticks, gather_rate, product_rate]
  constructor
  · ring
  · nlinarith [Nat.zero_le (r*m*n), Nat.zero_le (r*m), Nat.zero_le (r*n)]

theorem product_placed (l : Layout W b u r m n) (d : Material b A h ids t.mem)
    (c : Original b C t.mem) (a : Bounds w C A h) (wide : 3*(w+2) ≤ W.width)
    (live : t.halted = false) (code : At P t.pc (productProgram t.pc)) (limit : t.pc+97 ≤ L) :
    ∃ v, Returned W L P t v 97 (productTicks r m n) (productWrites b r m) ∧
      Result b C A h ids v.mem ∧
      ∀ k ≤ productTicks r m n, ∀ y ∈ (run P k t).support, Material b A h ids y.mem ∧
        Original b C y.mem := by
  obtain ⟨_, path, done⟩ := product_exact l d c a wide
  obtain ⟨v, ret, res⟩ := placed (post := Result b C A h ids) path done live code limit
  exact ⟨v, ret, res, fun k hk y hy =>
    ⟨d.keep l (ret.frame k hk y hy), c.keep l (ret.frame k hk y hy)⟩⟩

/-- The sole ABI for the combined call, including the original cleared data. -/
structure Entry (b : Bases) (C : Twice.Cleared m n) (A : IntTable u n) (h : Fin n → ℤ)
    (ids : Pairs r u) (s : Memory) : Prop where
  input : Input b A h ids s
  original : Original b C s

theorem Entry.keep (d : Entry b C A h ids s) (l : Layout W b u r m n)
    (fr : SameOutside (writes b r m n) s z) : Entry b C A h ids z := by
  have reg (j : ℕ) (lo : 210 ≤ j) (hi : j ≤ 230) (h1 : j ≠ 213) (h2 : j ≠ 214)
      (h3 : j ≠ 216) : j ∉ writes b r m n :=
    fun e => (Finset.mem_union.mp e).elim (l.reg j (by omega)) (l.fixed j lo hi h1 h2 h3)
  have free {p k : ℕ} (buf : Buffer W p k) (g : Disjoint (rg p k) (gathered b r n))
      (f : Disjoint (rg p k) (products b r m)) : Disjoint (rg p k) (writes b r m n) :=
    Finset.disjoint_union_right.mpr ⟨scan_disjoint buf gather_low g, protect buf f⟩
  refine ⟨d.input.transport fr (fun i lo hi => reg i lo (by omega))
    (free l.rows l.rowsFree l.rowsProd) (free l.shift l.shiftFree l.shiftProd)
    (free l.pairs l.pairsFree l.pairsProd),
    ?_, ?_, ?_, ?_, ?_, keepTable d.original.data (free l.matrix l.matrixGather l.matrixProd) fr,
    keepRow d.original.first (free l.target l.targetGather l.targetProd) fr⟩ <;>
    refine (fr _ (reg _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans ?_
  · exact d.original.num
  · exact d.original.base
  · exact d.original.target
  · exact d.original.mid
  · exact d.original.delta

/-- Width reserved for arithmetic, signed IDs and one packed key. The
address term of the machine envelope also covers dot product accumulation. -/
def width (u n w : ℕ) := max (max u.size n) (3*(w+2))

theorem material_exact (l : Layout W b u r m n) (d : Entry b C A h ids s)
    (a : Bounds w C A h) (wide : width u n w ≤ W.width) :
    ∃ z, ExactRun W materialText s z (ticks r m n) (writes b r m n) ∧ Result b C A h ids z := by
  have le : W.width ≤ (W.env 0).width := by simp only [Window.env]; omega
  unfold width at wide
  obtain ⟨v, first, stored⟩ := gather_exact l.toGatherLayout d.input a.rows a.shift
    (by omega) (by omega) (by omega)
  obtain ⟨z, second, done⟩ := product_exact l stored (d.original.gather l first.frame) a (by omega)
  exact ⟨z, (first.enlarge Finset.subset_union_left).seq (second.enlarge Finset.subset_union_right),
    done⟩

theorem material_run (l : Layout W b u r m n) (d : Entry b C A h ids s)
    (a : Bounds w C A h) (wide : width u n w ≤ W.width) :
    Runs W materialText s (ticks r m n) (writes b r m n)
      (fun z => Result b C A h ids z ∧ SameOutside (writes b r m n) s z) ∧
    PrefixIn materialText s (ticks r m n) (writes b r m n) := by
  obtain ⟨_, path, done⟩ := material_exact l d a wide
  exact ⟨path.runs ⟨done, path.frame⟩, path.writes⟩

theorem material_placed (l : Layout W b u r m n) (d : Entry b C A h ids t.mem)
    (a : Bounds w C A h) (wide : width u n w ≤ W.width)
    (live : t.halted = false) (code : At P t.pc (materialProgram t.pc)) (limit : t.pc+146 ≤ L) :
    ∃ v, Returned W L P t v 146 (ticks r m n) (writes b r m n) ∧ Result b C A h ids v.mem ∧
      ∀ k ≤ ticks r m n, ∀ y ∈ (run P k t).support, Entry b C A h ids y.mem := by
  obtain ⟨_, path, done⟩ := material_exact l d a wide
  obtain ⟨v, ret, res⟩ := placed (post := Result b C A h ids) path done live code limit
  exact ⟨v, ret, res, fun k hk y hy => d.keep l (ret.frame k hk y hy)⟩

#print axioms materialText
#print axioms materialProgram
#print axioms ticks
#print axioms product_placed
#print axioms material_exact
#print axioms material_run
#print axioms material_placed

end CVPRelease.LabelMaterial
