import ExactCVP.ReleaseCachePriceRate

/-! # Priced calls from resident data, with arbitrary intervening work -/

namespace CVPRelease.CachePrice

open LinftySVP.Algorithm (Memory State Program run bits)
open LinftySVP.Algorithm.Structured (At)
open GramCore (Data Column)
open GramRebase (cache scale)
open Spec (Basis Coeff)
open CVPBase (gsLengthSq)
open PickScan (Fraction)
open RationalChart (projectOff)

variable {m n b c F G k g a : ℕ} {A : Basis m n} {t : Fin m → ℚ}
    {X : Data m n} {y : Column m} {D : ℤ} {q : ℚ} {p : Fraction}
    {s z : State} {u v : Memory} {P : Program}

/-- All numerical consequences at a single site. The two PCs or limits
can be chosen independently and after the data and seed are fixed. -/
structure Prices (b F a : ℕ) (X : Data m n) (y : Column m) (D : ℤ)
    (A : Basis m n) (p : Fraction) (q : ℚ) : Prop where
  price : ∀ pc : ℕ, pc.size ≤ b → LayerCache.price F X y D pc ≤ layerFee b
  layer : ∀ k, LayerCache.increment m n k ≤ layerRoom b ∧
    LayerCache.next F m n k ≤ F + layerRoom b ∧
    (LayerCache.next F m n k).size ≤ cursorBits b
  current : ∀ k, WindowStep.inputBits (LayerCache.current X y D k) p ≤ fields (fields b)
  width : WindowStep.inputBits (cache D X y) p ≤ fields b
  time : ∀ L : ℕ, L.size ≤ b+9 →
    SpineRAM.timeBound n (WindowStep.inputBits (cache D X y) p)
      (SpineRAM.address a F n L) ≤ spineFee b
  records : let l := (Spine.plan (gsLengthSq A) q n).length
    F + 6 ≤ SpineRAM.top F l ∧ SpineRAM.top F l ≤ F + spineRoom b ∧
    SpineRAM.top F l - F ≤ spineRoom b ∧ (SpineRAM.top F l).size ≤ cursorBits b

theorem prices (h : Sizes b X y D) (front : F.size ≤ b) (base : a.size ≤ b)
    (raw : Raw b p) (A : Basis m n) (q : ℚ) : Prices b F a X y D A p q := by
  have ptr := plan_top h.rank (gsLengthSq A) q F
  exact ⟨fun _ pc => h.price front pc, fun k => ⟨increment_le h.rows h.rank k,
    (layer_next h.rows h.rank F k).2.1, layer_bits h.rows h.rank front k⟩,
    h.current raw, h.inputBits raw, fun _ cap => h.time raw base front cap,
    ptr.1,ptr.2.1,ptr.2.2.1,ptr.2.2.2 front⟩

/-- Both input arrays are below the high frontier. No restrictions are
placed on the contents of the prospective allocation or scratch registers. -/
structure Resident (b F g a : ℕ) (X : Data m n) (y : Column m) (D : ℤ)
    (A : Basis m n) (t : Fin m → ℚ) (u : Memory) : Prop where
  data : Instance b X y D A t
  front : F.size ≤ b
  layout : LayerCache.Layout g F m n
  packed : GramRAM.Packed u g X y
  high : 258 ≤ a
  room : a + CacheRAM.cells n ≤ F
  materialized : CacheRAM.Materialized a (cache D X y) u

namespace Resident

variable (r : Resident b F g a X y D A t u)
include r

theorem base : a.size ≤ b :=
  (Nat.size_le_size ((Nat.le_add_right ..).trans r.room)).trans r.front

theorem destination : SpineRAM.Layout a F n :=
  ⟨(by decide : 257 ≤ 258).trans r.high,(by decide : 257 ≤ 265).trans r.layout.front,.inl r.room⟩

theorem quote (raw : Raw b p) (q : ℚ) : Prices b F a X y D A p q :=
  prices r.data.toSizes r.front r.base raw A q

/-- An old bank remains callable after a prefix which preserves its region.
The next frontier may include other allocations. -/
theorem keep (old : FlagBank.Before F u v) (le : F ≤ G) (hg : G.size ≤ c) (wide : b ≤ c) :
    Resident c G g a X y D A t v := by
  have prev := r.layout.stop
  rw [Nat.succ_mul] at prev
  have high := r.layout.high
  have cacheHigh := r.high
  have endp := r.room
  exact ⟨r.data.widen wide,hg,⟨high,r.layout.stop.trans le⟩,
    FlagBank.packed r.packed (by omega) (by omega) old,cacheHigh,endp.trans le,
    SpineRAM.cache_keep r.materialized (fun i lo hi => old i (by omega) (by omega))⟩

/-- The caller need only keep the packed slice while setting the six
layer ports. The existing cache need not survive that setup. -/
theorem layer (same : ∀ i, g ≤ i → i < g+(n+1)*m → s.mem i = u i)
    (dim : s.mem 160 = (m : ℤ)) (rank : s.mem 161 = (n : ℤ))
    (loc : s.mem 162 = (g : ℤ)) (den : s.mem 163 = D)
    (cur : s.mem 164 = (F : ℤ)) (off : s.mem 170 = (k : ℤ)) (hk : k ≤ n)
    (live : s.halted = false) (site : At P s.pc (LayerCache.program s.pc))
    (host : P.length.size ≤ b) : ∃ z, LayerRun b g F X y D k P s z := by
  have code := (placement site (by rw [LayerCache.length]; decide)).2.trans host
  refine CachePrice.layer r.data r.front code r.layout ⟨dim,rank,loc,den,cur,off,?_⟩ hk live site
  intro j hj i
  have := Nat.mul_le_mul_right m hj
  exact (same _ (by omega) (by rw [Nat.succ_mul]; omega)).trans (r.packed j hj i)

/-- The descent consumes just the resident cache, the signed pair, the
zero offset and its two pointers. The entire host is a valid code limit. -/
theorem descent (seed : Seed b p q)
    (same : ∀ i, a ≤ i → i < a + CacheRAM.cells n → s.mem i = u i)
    (rank : s.mem 205 = (n : ℤ)) (loc : s.mem 210 = (a : ℤ)) (off : s.mem 211 = 0)
    (raw : rawAt s.mem 212 = p) (ptr : s.mem 217 = (F : ℤ))
    (live : s.halted = false) (site : At P s.pc (SpineRAM.program s.pc))
    (host : P.length.size ≤ b) :
    ∃ z, SpineRun b a F P.length A q (cache D X y) p P s z := by
  have cap := (placement site (by rw [SpineRAM.program_length]; decide)).1
  rw [SpineRAM.program_length] at cap
  exact spine r.data seed r.base r.front (host.trans (Nat.le_add_right ..)) r.destination
    ⟨rank,loc,off,congrArg Fraction.num raw,congrArg Fraction.den raw,
      SpineRAM.cache_keep r.materialized same⟩ ptr live site cap

end Resident

theorem LayerRun.old (h : LayerRun b g F X y D k P s z) :
    FlagBank.Before F s.mem z.mem := by
  intro i lo hi
  apply h.frame
  rw [LayerCache.writes, LayerCache.mem_region]
  omega

theorem SpineRun.old {L : ℕ} {C : LevelReuse.Cache n}
    (h : SpineRun b a F L A q C p P s z) : FlagBank.Before F s.mem z.mem := by
  intro i lo hi
  apply h.frame
  rw [SpineRAM.mem_writes]
  rintro (low | high)
  · have := SpineRAM.bank_low low
    omega
  · omega

/-- Movement words are untouched at every tick, independently of their
magnitudes, ordering, multiplicities and count. -/
theorem LayerRun.table (h : LayerRun b g F X y D k P s z)
    {r j : ℕ} {us : List (Coeff r)} (data : Edge.TableAt s.mem j us.get)
    (hi : 258 ≤ j) (endp : j + us.length*r ≤ F) :
    ∀ l ≤ LayerCache.ticks m n k, ∀ v ∈ (run P l s).support, Edge.TableAt v.mem j us.get :=
  fun _ hl _ hv => FlagBank.table data hi endp
    (fun _ lo lt => (h.during _ hl _ hv).2.2.prior _ (by omega) lt)

theorem SpineRun.table {L : ℕ} {C : LevelReuse.Cache n}
    (h : SpineRun b a F L A q C p P s z)
    {r j : ℕ} {us : List (Coeff r)} (data : Edge.TableAt s.mem j us.get)
    (hi : 258 ≤ j) (endp : j + us.length*r ≤ F) :
    ∀ l ≤ SpineRAM.fuel (gsLengthSq A) q C p, ∀ v ∈ (run P l s).support,
      Edge.TableAt v.mem j us.get :=
  fun _ hl _ hv => FlagBank.table data hi endp
    (fun _ lo lt => (h.during _ hl _ hv).2.1 _ (by omega) lt)

/-- The actual return uses a new packed base and a new cache. Its price
certificate does not assume a preserved parent cache or a new wire. -/
theorem LayerRun.resident (h : LayerRun b g F X y D k P s z) (src : Instance b X y D A t)
    (lay : LayerCache.Layout g F m n) (hk : k ≤ n) :
    Resident (fields b + cursorBits b) (z.mem 185).toNat (z.mem 180).toNat (z.mem 184).toNat
      (LayerCache.columns X y k) (LayerCache.rhs X y k) (z.mem 181)
      (Projector.image A k) (projectOff A k t) z.mem := by
  have r := h.execution.result
  have high := lay.front
  obtain ⟨l,u,v,w,e⟩ := LayerCache.order F m n k
  have bitsOut := h.bitsOut
  rw [r.ports.cursor, Setup.bits_nat] at bitsOut
  rw [r.ports.cursor,r.ports.cols,r.ports.dest,r.ports.den,
    Int.toNat_natCast,Int.toNat_natCast,Int.toNat_natCast]
  refine ⟨(src.suffix hk).widen (Nat.le_add_right ..), bitsOut.trans (Nat.le_add_left ..),
    ⟨?_,?_⟩,r.views.packed,by omega,le_rfl,h.cache⟩
  · exact high.trans (Nat.le_add_right ..)
  · rw [LayerCache.suffix_end F m hk]
    omega

#print axioms prices
#print axioms Resident.keep
#print axioms Resident.layer
#print axioms Resident.descent
#print axioms LayerRun.resident
#print axioms LayerRun.table
#print axioms SpineRun.table

end CVPRelease.CachePrice
