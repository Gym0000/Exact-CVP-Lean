import ExactCVP.Budget
import ExactCVP.«Sort»
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace Pilot.R

def setBuckets (s d : Fin 256) : Text := block
  [.const r[20] 0, .add r[220] s r[20], .add r[221] d r[20]]

def byKey (s d : Fin 256) : Text := .seq (setBuckets s d) B.sortCode

def byKeyWrites (u C dst : ℕ) := temps ∪ rg 220 2 ∪ rg dst (C+C+u)

theorem setBuckets_run {w : Window} {m : Memory} {s d : Fin 256} {src dst : ℕ}
    (hs : s.val = 209 ∨ s.val = 210) (hd : d.val = 211 ∨ d.val = 212)
    (sp : m s.val = (src:ℤ)) (dp : m d.val = (dst:ℤ))
    (high : 257 < src) (sep : src ≤ dst) (top : dst ≤ w.hi) :
    Runs w (setBuckets s d) m 3 (temps ∪ rg 220 2)
      (fun z => z 220 = (src:ℤ) ∧ z 221 = (dst:ℤ)) := by
  have sw : addressBits src ≤ (w.env 0).width := address_word (by omega)
  have dw : addressBits dst ≤ (w.env 0).width := address_word top
  have ns : s.val ≠ 20 := by omega
  have nd : d.val ≠ 20 := by omega
  have nd' : d.val ≠ 220 := by omega
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, ns, nd, nd', sp, dp, sw,dw,show bits (0:ℤ) = 0 from rfl]
    omega
  · simp [writesIn,Named.Op.lower, Op.writeAddress]
  · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ns, nd, nd', sp, dp]

theorem byKey_run {w : Window} {m : Memory} {src dst u k : ℕ} {f : Fin u → ℕ}
    {s d : Fin 256} (good : Good u k) (range : ∀ i, f i < 2^k)
    (hs : s.val = 209 ∨ s.val = 210) (hd : d.val = 211 ∨ d.val = 212)
    (size : m 202 = (u : ℤ)) (buckets : m 204 = ((2^k:ℕ) : ℤ))
    (sp : m s.val = (src : ℤ)) (dp : m d.val = (dst : ℤ))
    (keys : B.KeysAt m src f)
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+2^k+2^k+u ≤ w.hi) :
    Runs w (byKey s d) m (3+41*(u+1)) (byKeyWrites u (2^k) dst)
      (fun z => B.SortedAt z dst (2^k) f) := by
  have pow0 : (0:ℤ) ≤ ((2^k:ℕ):ℤ) := Int.natCast_nonneg _
  have st := setBuckets_run (w := w) hs hd sp dp high (by omega) (by omega)
  have mid := st.seq (t₂ := B.sortCode) (j := 41*(u+1)) (F := temps ∪ rg dst (2^k+2^k+u))
      (next := fun z => B.SortedAt z dst (2^k) f) (by
    rintro v frame ⟨a,b⟩
    refine B.sort_run good.pos (by positivity) good.buckets range
      ((frame 202 (by simp)).trans size) ((frame 204 (by simp)).trans buckets)
      a b ?_ high sep (by omega)
    intro i
    exact (frame _ (by simp only [Finset.mem_union,mem_temps,mem_rg]; omega)).trans (keys i))
  apply mid.mono _ le_rfl (fun _ _ h => h)
  intro i hi
  simp only [byKeyWrites,Finset.mem_union] at hi ⊢
  rcases hi with h | h | h
  · exact Or.inl h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

variable {u n k : ℕ}

theorem sortedKeep {m z : Memory} {p C : ℕ} {f : Fin u → ℕ} 
    (h : B.SortedAt m p C f)
    (fr : ∀ a, p ≤ a → a < p+C+C+u → z a = m a) : B.SortedAt z p C f := by
  refine ⟨fun c hc => (fr _ (by omega) (by omega)).trans (h.1 c hc),?_⟩
  intro c hc
  obtain ⟨o,ho,oo,all⟩ := h.2 c hc
  refine ⟨o,ho,(fr _ (by omega) (by omega)).trans oo, fun i => ?_⟩
  exact (fr _ (by omega) (by omega)).trans (all i)

namespace Input
variable (I : Input u n k)

def Keyed (m : Memory) :=
  I.Desc m ∧ B.KeysAt m I.l I.f ∧ B.KeysAt m I.r I.g

def Sorted (m : Memory) :=
  I.Desc m ∧ B.SortedAt m I.h (2^k) I.f ∧ B.SortedAt m I.j (2^k) I.g

theorem low_l : 257 < I.l := by
  unfold l xp ap
  simp only [Nat.add_assoc]
  exact I.low.trans_le (Nat.le_add_right ..)

theorem low_h : 257 < I.h := by
  unfold h r
  exact I.low_l.trans_le (by omega)

theorem mid_le (g : Good u k) : I.j + 2^k + 2^k + u ≤ I.win.hi := by
  have := I.address_fit g
  unfold out at this
  omega

theorem desc_keep_sort {m z : Memory} {p : ℕ} (hp : 257 < p) (hd : I.Desc m)
    (fr : SameOutside (byKeyWrites u (2^k) p) m z) : I.Desc z := by
  apply I.desc_frame hd
  intro i hi hi'
  exact fr i (by simp only [byKeyWrites,Finset.mem_union,mem_temps,mem_rg]; omega)

def bothSort : Text := .seq (byKey r[209] r[211]) (byKey r[210] r[212])

theorem bothSort_run {m : Memory} (g : Good u k) (input : I.Keyed m) :
    Runs I.win bothSort m ((3+41*(u+1))+(3+41*(u+1))) I.Writes I.Sorted := by
  obtain ⟨de,left,right⟩ := input
  have pow0 : (0:ℤ) ≤ ((2^k:ℕ):ℤ) := Int.natCast_nonneg _
  obtain ⟨_,ru,_,rC,_,_,_,_,a,_,c,_,_⟩ := id de
  have low := I.low_l
  have high := I.low_h
  have endh : I.h + 2^k + 2^k + u = I.j := rfl
  have hp : I.l+u = I.r := rfl
  have hr : I.r+u = I.h := rfl
  have top := I.mid_le g
  have first := byKey_run (w := I.win) (s := r[209]) (d := r[211]) g I.f_lt (.inl rfl)
    (.inl rfl) ru rC a c left low (by omega) (by omega)
  have both := first.seq (t₂ := byKey r[210] r[212]) (F := byKeyWrites u (2^k) I.j)
    (j := 3+41*(u+1)) (next := I.Sorted) (by
      intro s fs out
      have de' := I.desc_keep_sort high de fs
      have right' : B.KeysAt s I.r I.g := by
        intro i
        exact (fs _ (by simp only [byKeyWrites, Finset.mem_union, mem_rg, mem_temps]; omega)).trans (right i)
      obtain ⟨_,ru',_,rC',_,_,_,_,_,b',_,d',_⟩ := id de'
      have second := byKey_run (w := I.win) (s := r[210]) (d := r[212]) g I.g_lt (.inr rfl)
        (.inr rfl) ru' rC' b' d' right' (by omega) (by omega) top
      apply second.result
      intro z fz res
      refine ⟨I.desc_keep_sort (p := I.j) (by omega) de' fz, sortedKeep out ?_,res⟩
      intro i hi hit
      exact fz i (by simp only [byKeyWrites,Finset.mem_union,mem_temps,mem_rg]; omega))
  apply both.mono _ le_rfl (fun _ _ h => h)
  intro i hi
  simp only [byKeyWrites, Writes, out, Finset.mem_union, mem_rg, mem_temps, Nat.add_sub_cancel] at hi ⊢
  omega

end Input
end Pilot.R
