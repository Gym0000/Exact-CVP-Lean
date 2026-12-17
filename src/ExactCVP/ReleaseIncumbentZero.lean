import ExactCVP.ReleaseIncumbentBoundary

/-! # Two real update sites and extraction on a zero-dimensional schedule -/

namespace CVPRelease.Incumbent

open CVP.Checks.AVW.Minimum (Coord)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

namespace Boundary

def flat : Split.IntInput 2 1 1 0 :=
  ⟨fun _ => Fin.elim0,fun _ => Fin.elim0,fun _ => Fin.elim0,by decide,by decide,by decide⟩

def slab (i : Fin 2) : Split.BlockId 2 1 1 1 :=
  (⟨i.val,i.isLt⟩,⟨0,by decide⟩,⟨0,by decide⟩)

def only : Coord 1 := (0,0,0)

def stream : List (Reply 2 1 1 1) := [(slab 0,some only),(slab 1,some only)]

theorem order : stream.map Prod.fst = Split.schedule 2 1 1 1 := by decide

theorem flat_choice :
    stream.foldl (update (flat.search (by decide))) none = some (fallback flat) ∧
    totalTicks flat (by decide) stream none = 88 := by decide

/-- All base pointers coincide at the exclusive bound. Every unused old
word, including the first key, can be giant. -/
def flatWords (i : Fin 2) : ℕ → ℤ
  | 130 => 2
  | 131 | 132 | 134 | 250 => 1
  | 135 | 136 | 137 => 300
  | 138 | 141 => i.val
  | 133 | 139 | 140 | 251 | 252 | 253 => 0
  | 142 | 143 | 144 | 145 => if i.val = 0 then giant else 0
  | _ => giant

noncomputable def site (i : Fin 2) := caller (flatWords i)

def narrow := window 2 1 1 0 1 300 300 300 0

theorem narrow_layout : Layout narrow 2 1 1 0 1 300 300 300 0 :=
  layout _ _ _ _ _ _ ⟨by decide,by decide,by decide⟩

theorem flat_fit : Fits flat 0 := by
  constructor <;> intro i r <;> exact Fin.elim0 r

theorem flat_args (i : Fin 2) : Args 0 300 300 300 (slab i) (site i).mem :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem flat_rows (i : Fin 2) : Rows flat 300 300 300 (site i).mem := by
  constructor <;> intro j r <;> exact Fin.elim0 r

theorem flat_result (i : Fin 2) : BlockABI.Result (site i).mem (some only) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem begin_empty : Cached flat none (site 0).mem := rfl
theorem occupied : Cached flat (some (fallback flat)) (site 1).mem :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem tie_frame :
    ∃ t, Return narrow 83 program (site 1) t 75 42 scratch ∧
      t.mem 141 = 1 ∧ t.mem 142 = 0 ∧ t.mem 145 = 0 ∧
      PrefixIn text (site 1).mem 42 scratch := by
  have input : Input flat 300 300 300 (slab 1) (some (fallback flat)) (some only) (site 1).mem :=
    ⟨flat_args _,flat_rows _,flat_result _,occupied⟩
  obtain ⟨t,ret,pre,_,out,_⟩ := update_placed (L := 83) (s := site 1) (by decide)
    narrow_layout flat_fit input rfl updateHere (by change 2+75 ≤ 83; decide)
  have old : Cached flat (some (fallback flat)) t.mem := out.cache
  exact ⟨t,ret,old.1,old.2.1,old.2.2.2.2,pre⟩

/-- First the unoccupied cache is overwritten, then a different triple
of equal score loses. The origin returned by extraction is a real reply.
Both epilogues run at PC 2, the second falls through to PC 77. -/
theorem zero_dim_schedule :
    (site 0).mem 145 = giant ∧
    ∃ u v z, Return narrow 83 program (site 0) u 75 45 writes ∧
      Carries u.mem (site 1).mem ∧ Return narrow 83 program (site 1) v 75 42 writes ∧
      Return narrow 83 program v z 6 1 extractWrites ∧
      run program 43 (site 1) = PMF.pure z ∧ z.pc = 83 ∧
      z.mem 141 = 1 ∧ z.mem 142 = 0 ∧ z.mem 143 = 0 ∧ z.mem 144 = 0 ∧ z.mem 145 = 0 ∧
      (u.time-(site 0).time) + ((v.time-(site 1).time) + (z.time-v.time)) ≤ narrow.unit 83 * 88 := by
  have input : Input flat 300 300 300 (slab 0) none (some only) (site 0).mem :=
    ⟨flat_args _,flat_rows _,flat_result _,begin_empty⟩
  obtain ⟨u',ru',_,_,post,_⟩ := update_placed (L := 83) (s := site 0) (by decide)
    narrow_layout flat_fit input rfl updateHere (by change 2+75 ≤ 83; decide)
  have tag : u'.mem 141 = 1 := post.cache.1
  have first : Return narrow 83 program (site 0) u' 75 45 writes := ru'
  have pass : Carries u'.mem (site 1).mem := by
    refine ⟨tag.symm,fun _ i lo hi => ?_⟩
    interval_cases i
    · exact post.cache.2.1.symm
    · exact post.cache.2.2.1.symm
    · exact post.cache.2.2.2.1.symm
    · exact post.cache.2.2.2.2.symm
  obtain ⟨v,tie,_,_,_⟩ := tie_frame
  have second := tie.enlarge scratch_sub
  have extCode : At program v.pc (extractCode v.pc) := by
    have pc : v.pc = 77 := tie.pc
    rw [pc]
    exact At.second (a := lowered text) (b := lowered extractText) here
  have kept : Cached flat (some (fallback flat)) v.mem :=
    occupied.keep (tie.frame 42 le_rfl _ (by rw [tie.span.run, PMF.mem_support_pure_iff]))
  obtain ⟨z,finish,_,_,out,_⟩ := extract_placed (W := narrow) (L := 83) narrow_layout.room
    kept tie.live extCode (by rw [tie.pc]; change 2+75+6 ≤ 83; decide)
  have last : Return narrow 83 program v z 6 1 extractWrites := finish
  have consecutive : run program (42+1) (site 1) = PMF.pure z := by
    rw [run_add, tie.span.run, PMF.pure_bind, last.span.run]
  have pay := Nat.add_le_add (Nat.sub_le_iff_le_add'.mpr first.span.time)
    (Nat.add_le_add (Nat.sub_le_iff_le_add'.mpr second.span.time)
      (Nat.sub_le_iff_le_add'.mpr last.span.time))
  rw [← Nat.mul_add,← Nat.mul_add] at pay
  exact ⟨rfl,u',v,z,first,pass,second,last,consecutive,by rw [last.pc,tie.pc]; rfl,
    out.cache.1,out.triple.x,out.triple.y,out.triple.z,out.cache.2.2.2.2,pay⟩

#print axioms tie_frame
#print axioms zero_dim_schedule
end Boundary

end CVPRelease.Incumbent
