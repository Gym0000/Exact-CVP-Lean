import ExactCVP.ReleaseOriginalCastStage

/-!
# Deterministic paths with separately priced windows

A short host detects first return. This lets the exact write certificate
and a sharper local cost proof use precisely the same time and exit state.
-/
namespace CVPRelease.OriginalCast

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside fragment_seq)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local)
open EndLeaf (shortHost short_at)
open Edge (ExactRun)

variable {W V : Window} {T U : Text} {u v z : Memory} {i j k b : ℕ} {E F : Finset ℕ}
    {s y : State} {P code : Program}

theorem expand (h : ExactRun W T u v k E) (cells : W.hi ≤ V.hi) (width : W.width ≤ V.width) :
    ExactRun V T u v k E := by
  refine ⟨?_,h.frame,h.writes⟩
  intro x hx
  obtain ⟨a,mem,pc,live,placed⟩ := h.steps x hx
  refine ⟨a,mem,pc,live,?_⟩
  intro host on here L le
  have path := placed host on here L le
  have digits : addressBits (max W.hi L) ≤ addressBits (max V.hi L) :=
    Nat.size_le_size (max_le_max cells le_rfl)
  have within : (W.env L).width ≤ (V.env L).width :=
    Nat.add_le_add_right (Nat.add_le_add width digits) _
  exact ⟨path.run,path.prefix.mono cells within,path.time.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (PublicCopy.unit_mono cells width le_rfl)) _)⟩

def Path (T : Text) (E : Finset ℕ) (u v : Memory) := ∃ W k, ExactRun W T u v k E

def Returns (T : Text) (E : Finset ℕ) (u : Memory) := ∃ v, Path T E u v

theorem Path.join (h : Path T E u v) (tail : Path U F v z) :
    Path (.seq T U) (E ∪ F) u z := by
  obtain ⟨w,k,p⟩ := h
  obtain ⟨w',j,r⟩ := tail
  let W : Window := ⟨258,max w.hi w'.hi,max w.width w'.width,by decide⟩
  have one := expand (V := W) p (le_max_left ..) (le_max_left ..)
  have two := expand (V := W) r (le_max_right ..) (le_max_right ..)
  exact ⟨W,k+j,(one.enlarge Finset.subset_union_left).seq
    (two.enlarge Finset.subset_union_right)⟩

theorem Path.thenRun (h : Path T E u v) (tail : Returns U F v) :
    Returns (.seq T U) (E ∪ F) u := by
  obtain ⟨w,r⟩ := tail
  exact ⟨w,h.join r⟩

theorem returns_of_runs {post : Memory → Prop} (r : Runs W T u k E post) :
    Returns T E u := by
  obtain ⟨y,i,path,_,_,fr,wr⟩ := r
  exact ⟨y,W,i,path,fr,wr⟩

def copyText (xs : List Transfers.Link) := block (Transfers.ops xs)

/-- A finite list of actual source words has a common width on any memory. -/
theorem copy_returns (xs : List Transfers.Link) (ok : Transfers.valid xs) (u : Memory) :
    Returns (copyText xs) (Transfers.touched xs) u := by
  let width := fun e => bits (Transfers.read u (Transfers.src e))
  have small : Transfers.bounded xs (xs.toFinset.sup width) u :=
    fun x hx => Finset.le_sup (f := width) (List.mem_toFinset.mpr hx)
  obtain ⟨v,r,_⟩ := Transfers.prepare ok small
  exact ⟨v,_,_,r.exactRun rfl⟩

/-- In the host ending immediately after the fragment there is only one
live return time at its end. No behavior past return is assumed of callers. -/
theorem first_time (p : run (shortHost s.pc code) i s = PMF.pure y)
    (on : y.halted = false) {w : State} (pc : w.pc = s.pc + code.length)
    (r : run (shortHost s.pc code) j s = PMF.pure w) : i ≤ j := by
  by_contra! lt
  have inside := EndLeaf.local_control (count := i) (short_at s.pc code)
    (s := s) (fun _ hi _ h => MatVec.live_prefix p on hi h)
  have seen : w ∈ (run (shortHost s.pc code) j s).support := by rw [r]; simp
  exact (inside.2 j lt w seen).2.1.ne pc

theorem Returns.align (h : Returns T E s.mem)
    (image : fragment ctl (lowered T) s.pc = code)
    (live : s.halted = false) (localRun : Local (shortHost s.pc code) s y b)
    (pc : y.pc = s.pc+code.length) :
    ∃ W k, ExactRun W T s.mem y.mem k E ∧ k ≤ b ∧
      ∀ P, At P s.pc code → run P k s = PMF.pure y ∧ Local P s y b := by
  obtain ⟨v,w,i,path⟩ := h
  obtain ⟨j,hj,r⟩ := localRun.run
  have site : At (shortHost s.pc code) s.pc (fragment ctl (lowered T) s.pc) := by
    rw [image]
    exact short_at _ _
  obtain ⟨x,loc,on,mem,span,_⟩ := path.placed (post := fun m => m = v)
    rfl _ s rfl live site _ le_rfl
  have endPC : x.pc = s.pc+code.length := by
    rw [← image, LinftySVP.Algorithm.Structured.fragment_length]
    exact loc
  have trace := span.run
  obtain rfl : i = j := Nat.le_antisymm (first_time trace on pc r)
    (first_time r localRun.live endPC trace)
  have eq : x = y := (PMF.mem_support_pure_iff ..).mp (by
    rw [← r,trace]; simp : x ∈ (PMF.pure y).support)
  subst x v
  refine ⟨w,i,path,hj,?_⟩
  intro host placed
  have same := EndLeaf.local_control (count := i) placed
    (fun _ hi _ h => MatVec.live_prefix r localRun.live hi h)
  have law := (same.1 i le_rfl).trans r
  exact ⟨law,⟨i,hj,law⟩,localRun.time,localRun.live⟩

theorem Returns.path (h : Returns T E s.mem) (image : fragment ctl (lowered T) s.pc = code)
    (live : s.halted = false) (localRun : Local (shortHost s.pc code) s y b)
    (pc : y.pc = s.pc+code.length) : Path T E s.mem y.mem := by
  obtain ⟨w,i,e,_⟩ := h.align image live localRun pc
  exact ⟨w,i,e⟩

#print axioms copyText
#print axioms Path.join
#print axioms Returns.align
end CVPRelease.OriginalCast
