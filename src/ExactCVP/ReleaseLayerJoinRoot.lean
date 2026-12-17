import ExactCVP.ReleaseLayerJoinMiddle

/-! # Quota-limited root with an actual RAM subtraction -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem

namespace CVPRelease.LayerJoin
open RouteKeysRAM (Table)
open Edge (ExactRun)

variable {W : Window} {a : Table} {p : Buffers} {N B k : ℕ} {m s u y v : Mem}
  {xs : List (Fin a.u)}

def rootBudget (a : Table) (B : ℕ) :=
  a.clock + (a.radixBits*(65*a.u+27)+61*a.u+20*B+29)

noncomputable def rootSteps (a : Table) (B k : ℕ) :=
  2 + (k + (13 + EmitPairs.ticks a.n (topHits a B).length))

structure RootPath (W : Window) (a : Table) (p : Buffers) (N B : ℕ) (xs : List (Fin a.u))
    (m s u y v : Mem) (k : ℕ) : Prop where
  save : ExactRun W (block saveOps) m s 2 {219}
  initial : s 219 = (B : ℤ)
  producer : ExactRun W RouteKeysRAM.withRoot s u k (beforeRoot a p B)
  bound : k ≤ rootBudget a B
  built : RootPass.Built (p.scan a) a.keys p.ids a.key (Radix.passes a.key xs a.radixBits) a.side B u
  suffix : Finish W a p N (topHits a B) rootAdapter 13 u y v

/-- The old and new quota are read from distinct physical words. No
initial copy in 219 and no bound by the number of input rows is needed. -/
theorem root_path (l : RootSpace W a p N B) (h : Entry a p N xs m) (quota : m 204 = (B : ℤ)) :
    ∃ s u y v k, RootPath W a p N B xs m s u y v k := by
  obtain ⟨s,store,initial,sf,sw⟩ := save_exact l.keys.room l.scan.quota quota
  have start := h.save l sf
  obtain ⟨u,k,steps,le,built,fr,pre⟩ := RouteKeysRAM.root_run l.keys start.input start.stream
    l.scan (RouteKeysRAM.pairs l.keys l.idsFit) l.idTmp rfl start.args.hits start.args.temp
    ((sf 204 (by decide)).trans quota)
  have same := l.before_free.keep fr
  have input := same.input start.input
  have left : u 204 = ((B-(topHits a B).length : ℕ) : ℤ) := by
    have eq := (Chronology.rootPass_visits (Middle.byHome a.key) a.side B).2.1
    rw [topHits,← eq]
    exact built.result.quota
  have moves := rootAdapter_exact l input (same.args start.args)
    ((fr 219 l.saved).trans initial) left
  obtain ⟨y,v,suffix⟩ := finish (hs := topHits a B) l.toSpace (topHits_le a B)
    input built.result.out moves
  exact ⟨s,u,y,v,k,⟨store,sf,sw⟩,initial,⟨steps,fr,pre⟩,le,built,suffix⟩

theorem RootPath.exact (r : RootPath W a p N B xs m s u y v k) :
    ExactRun W root m v (rootSteps a B k) (rootWrites a p B) :=
  append r.save (append r.producer r.suffix.exact)

theorem RootPath.steps_le (r : RootPath W a p N B xs m s u y v k) :
    rootSteps a B k ≤ rootTicks a B :=
  Nat.add_le_add_left (Nat.add_le_add r.bound
    (Nat.add_le_add_left (emit_mono a.n (topHits_le a B)) _)) _

structure RootResult (a : Table) (p : Buffers) (N B : ℕ) (m v : Mem) : Prop where
  kept : Preserved a m v
  input : RouteKeysRAM.Input a v
  args : Descriptors p N v
  emitted : Emitted a p N (topHits a B) v
  triples : WordsAt v p.hits (Middle.words (topHits a B))
  output : WordsAt v p.newX (cw (Peel.last a.M (Shear.order a.d a.m) (rows a) B))
  length : v 212 = ((last a B).length : ℤ)
  routes : WordsAt v p.newR ((topHits a B).map fun h => (EmitPairs.route a.R (2*N) h : ℤ))
  debit : v 212 = m 204 - v 204
  remaining : v 204 = ((B-(topHits a B).length : ℕ) : ℤ)
  events : v 202 = ((Chronology.rootPass (Middle.byHome a.key) a.side B).events : ℤ)
  cursor : v 205 = ((p.hits + 3*(topHits a B).length : ℕ) : ℤ)
  stopped : v 202 = (a.u : ℤ) ∨ v 204 = 0
  trace : Chronology.Trace a.key a.side
    ((List.finRange a.u).take (Chronology.rootPass (Middle.byHome a.key) a.side B).events)
    (topHits a B)

theorem RootPath.result (r : RootPath W a p N B xs m s u y v k) (l : RootSpace W a p N B)
    (h : Entry a p N xs m) (quota : m 204 = (B : ℤ)) (level : a.j = 0) :
    RootResult a p N B m v := by
  have kept := l.free.keep r.exact.frame
  have e := r.suffix.result
  have scan := r.built.result
  have reg (q : ℕ) (lo : 34 ≤ q) (hi : q < 210) :=
    r.suffix.exact.frame q (l.after_reg (topHits_le a B) lo hi)
  have left : v 204 = ((B-(topHits a B).length : ℕ) : ℤ) := by
    rw [reg _ (by decide) (by decide),topHits,
      ← (Chronology.rootPass_visits (Middle.byHome a.key) a.side B).2.1]
    exact scan.quota
  have cnt : v 212 = ((topHits a B).length : ℤ) := e.input.args.count
  have idx := reg 202 (by decide) (by decide)
  refine ⟨kept,kept.input h.input,kept.args h.args,e,e.input.triples,?_,?_,e.words.2,?_,left,
    idx.trans scan.idx,(reg 205 (by decide) (by decide)).trans scan.ptr,?_,
    Chronology.rootPass_trace (Middle.byHome_exact a.key) a.side B⟩
  · change WordsAt v p.newX (cw (last a B))
    rw [last_eq a B level]
    exact e.words.1
  · rw [last_eq a B level,List.length_map,cnt]
  · rw [cnt,quota,left,Int.ofNat_sub (topHits_le a B)]
    omega
  · rw [idx,reg 204 (by decide) (by decide)]
    exact scan.stopped

theorem root_run (l : RootSpace W a p N B) (h : Entry a p N xs m)
    (quota : m 204 = (B : ℤ)) (level : a.j = 0) :
    Runs W root m (rootTicks a B) (rootWrites a p B) (RootResult a p N B m) := by
  obtain ⟨s,u,y,v,k,r⟩ := root_path l h quota
  exact ⟨v,rootSteps a B k,r.exact.steps,r.steps_le,r.result l h quota level,
    r.exact.frame,r.exact.writes⟩

/-- For genuine last digits every emitted next word is zero. -/
theorem RootResult.consumed (r : RootResult a p N B m v) (final : ∀ i, a.R i < 2*N) :
    ∀ i : Fin (topHits a B).length, v (p.newR+i.val) = 0 :=
  r.emitted.empty_routes final

end CVPRelease.LayerJoin
