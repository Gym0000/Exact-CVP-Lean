import ExactCVP.ReleasePopArraysSupport

/-! # Bounding the actual cache reconstruction and table inputs -/
namespace CVPRelease.PopArrays

open LinftySVP.Algorithm (Program State bits)
open ListSpine (desc Descent)
open RootReturn (Data)
open RiseLoop (Request base free)
open SpineLaw (Table)
open AuxEntry (Job Valid)
open LayerPrice (Controls DataFits)
open GramScale (columns rhs)

variable {m n L b H g a i unit grow : ℕ} {D : Data m n} {P : Program} {s v u : State}
    {xs : Table} {hi : i+1 < (desc D H g a).frames.length}

/-- The reconstruction price reads the original packed array. Its allocation
ends at exactly the address used as the new forest argument frontier. -/
theorem reconstruction (cert : Original D L)
    (act : RisePrice.Active (desc D H g a) D.d (entryWidth n L b) grow i hi xs u)
    (hg : grow.size ≤ b) :
    let j := popped D H g a i hi xs u
    LayerCache.price j.free j.X j.y j.D (u.pc+31) ≤ cacheFee n L b ∧
    j.afterCache.size ≤ CachePrice.cursorBits (callWidth n L b) ∧
    j.afterCache ≤ j.free + CachePrice.layerRoom (callWidth n L b) := by
  intro j
  have data : CachePrice.Sizes (callWidth n L b) j.X j.y j.D :=
    (unsplit (b := b) cert).data.toSizes.mono ((source_le ..).trans (entry_le ..))
  have front : j.free.size ≤ callWidth n L b := cursor act hg
  exact ⟨data.price front (code act (by decide : 31 ≤ 3931)),
    CachePrice.layer_bits data.rows data.rank front j.cur.start,
    (CachePrice.layer_next data.rows data.rank j.free j.cur.start).2.1⟩

/-- The word bound also covers the target from the previous physical record. -/
theorem pairs (down : Descent D H g a P s v)
    (req : Request (desc D H g a) P v unit i hi xs u) (high : 265 ≤ base u.mem)
    (act : RisePrice.Active (desc D H g a) D.d b grow i hi xs u) :
    let j := popped D H g a i hi xs u
    CachePrice.Raw (RisePrice.wordBits b) j.raw ∧
    CachePrice.Raw (RisePrice.wordBits b) j.margin := by
  intro j
  have record : AuxEntry.Record j u.mem := (AuxRequest.facts down.original req high).2
  have word (k : ℕ) (lo : 170 ≤ k) (up : k ≤ 179) :
      bits (u.mem k) ≤ RisePrice.wordBits b := by
    have h := act.widths.current k lo up
    rw [RisePrice.signed_eq] at h
    exact (Nat.le_succ _).trans h
  rw [← record.margin]
  refine ⟨⟨?_,?_⟩,word 177 (by decide) (by decide),word 178 (by decide) (by decide)⟩
  · rw [← record.num]
    exact word _ (by decide) (by decide)
  · rw [← record.den]
    exact word _ (by decide) (by decide)

/-- All non-array controls at the entry to the weight and chart prefix. -/
theorem controls (cert : Original D L) (down : Descent D H g a P s v)
    (req : Request (desc D H g a) P v unit i hi xs u) (high : 265 ≤ base u.mem)
    (act : RisePrice.Active (desc D H g a) D.d (entryWidth n L b) grow i hi xs u)
    (hg : grow.size ≤ b) :
    let j := popped D H g a i hi xs u
    Controls j.args j.raw j.rows (u.pc+31+324) (W n L b) := by
  intro j
  have e := emission req act j.afterCache
  have index : j.cur.result.index ≤ (2*n)^3 :=
    e.index.2.trans (Nat.pow_le_pow_left (SpineBudget.logarithm_le n) 3)
  have cols : j.cur.cols ≤ n := Nat.sub_le ..
  have front := (reconstruction cert act hg).2.1
  have pair := (pairs down req high act).1
  obtain ⟨_,signed,count,_⟩ := children cert act
  have pos : (u.pc+31+324).size ≤ W n L b :=
    (code act (by decide : 31+324 ≤ 3931)).trans (call_le ..)
  have words : RisePrice.wordBits (entryWidth n L b) ≤ W n L b := by unfold W; omega
  refine ⟨show n ≤ W n L b from ?_,show j.cur.cols ≤ W n L b from ?_,
    show j.cur.result.index ≤ W n L b from ?_,show 6 ≤ W n L b from ?_,
    front.trans ?_,pair.num.trans words,pair.den.trans words,
    fun r k => (signed r k).trans ?_,count.trans ?_,pos⟩
  all_goals unfold W; rw [Nat.pow_eq]; omega

/-- A layout proof suffices for all three addresses. The cache bound comes
from the inherited data, independently of the table machine's execution. -/
theorem assemble {j : Job m n} {pc w : ℕ} (ok : Valid j)
    (c : Controls j.args j.raw j.rows (pc+324) w)
    (data : DataFits j.cols j.rhs j.den w) (small : ChartPack.Small j.current w) :
    AuxScalar.ArrayBounds j pc w := by
  have shape : LayerPrice.Shape j.args m j.cur.cut w :=
    ⟨data.ambient,c.original,j.dimensions.1.le.trans data.rank,Nat.zero_le _,
      c.exponent,c.index,c.confidence,j.cut_le.trans data.rank,c.frontier,ok.args.2⟩
  have ptr {p k : ℕ} (h : p+k ≤ j.afterCache) : p.size ≤ w :=
    (Nat.size_le_size ((Nat.le_add_right ..).trans h)).trans c.frontier
  exact ⟨shape,data.columns,data.denominator,c.numerator,c.divisor,c.children,c.count,small,
    ptr ok.layout_at.colsEnd,ptr ok.layout_at.childEnd,ptr ok.context.room,c.position⟩

/-- The concrete table contract and the separate cost of rebuilding the layer. -/
theorem at_request (cert : Original D L) (down : Descent D H g a P s v)
    (hd : D.width ≤ b) (hh : H.size ≤ b) (hp : v.pc.size ≤ b) (hg : grow.size ≤ b)
    (req : Request (desc D H g a) P v unit i hi xs u) (high : 265 ≤ base u.mem)
    (limit : free u.mem ≤ (desc D H g a).firstFree+n*grow) :
    let j := AuxRequest.job (desc D H g a) (columns D.A D.t) (rhs D.A D.t) i hi xs u
    AuxScalar.ArrayBounds j (u.pc+31) (W n L b) ∧
    LayerCache.price j.free j.X j.y j.D (u.pc+31) ≤ cacheFee n L b := by
  intro j
  have act := active cert down hd hh hp req limit
  have ok : Valid j := (AuxRequest.facts down.original req high).1
  obtain ⟨layer,small⟩ := projected cert down req high
  have le : LayerPrice.expanded (LayerPrice.expanded (InputBounds.W L)) ≤ W n L b := by
    unfold W
    omega
  refine ⟨assemble ok (controls cert down req high act hg)
    (layer.data.mono ((LayerPrice.le_expanded _).trans le)) ?_,
    (reconstruction cert act hg).1⟩
  exact ⟨small.scale.trans le,fun k => (small.before k).trans le,
    fun k => (small.target k).trans le,fun k r => (small.entry k r).trans le⟩

#print axioms reconstruction
#print axioms pairs
#print axioms controls
#print axioms assemble
#print axioms at_request

end CVPRelease.PopArrays
