import ExactCVP.ReleaseTurnTableLoop
import ExactCVP.ReleaseTurnTableOrder

/-! # The exact returning computation on six raw ports -/

namespace CVPRelease.TurnTable

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)

variable {W : Window} {s u : Memory} {X c Y h N f n : ℕ}

/-- The postcondition doesn't refer to the previous contents of the destination. -/
structure Result (X c Y h N f : ℕ) (u : Memory) : Prop where
  args : Inputs X c Y h N u
  base : u 150 = (f:ℤ)
  length : u 151 = (count c h N:ℤ)
  next : u 212 = ((f+3*count c h N:ℕ):ℤ)
  table : WordsAt u f (encode (requests X c Y h N))

theorem footprint (f c h N : ℕ) :
    let E := writes f (count c h N)
    ({20,21,22,150} : Finset ℕ) ⊆ E ∧ region f c ⊆ E ∧ event (f+3*c) ⊆ E ∧
      ({21,22,151} : Finset ℕ) ⊆ E ∧ region (f+3*c+3) (c*h*N) ⊆ E := by
  intro E
  unfold E
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro i hi <;>
    simp only [mem_writes, mem_region, mem_event, Finset.mem_insert, Finset.mem_singleton,
      count] at hi ⊢ <;> omega

theorem exact_in (lim : Limits W X c Y h N) (hf : 258 ≤ f) (endp : f+3*count c h N ≤ W.hi)
    (args : Inputs X c Y h N s) (free : s 212 = (f:ℤ)) :
    ∃ u, ExactRun W text s u (ticks c h N) (writes f (count c h N)) ∧ Result X c Y h N f u := by
  have directGen : Generator W X c Y h N c (direct X) (block directOps) 4 :=
    fun _ hk _ => direct_exact lim hk
  have hotGen : Generator W X c Y h N (c*h*N) (hotAt X Y h N) hotText 9 :=
    fun _ hk _ => hot_exact lim hk
  unfold count at endp
  obtain ⟨_, p, one, full, zero, base⟩ := start_exact lim (by omega) args free
  have args1 := args.keep p.frame (by
    intro i lo hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega)
  obtain ⟨b, q, args2, one2, ptr2, cold⟩ := pass_exact hf (by omega) directGen args1 one full
    zero ((p.frame 212 (by decide)).trans free)
  obtain ⟨_, v, ptr3, mid⟩ := event_exact (by omega) (by omega) one2 ptr2 (zero_exact lim.room b)
  have args3 := args2.keep v.frame (by intro i lo hi; rw [mem_event]; omega)
  obtain ⟨_, w, full', zero', total⟩ := reset_exact lim args3
    ((v.frame 20 (by rw [mem_event]; omega)).trans one2)
  have args4 := args3.keep w.frame (by
    intro i lo hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega)
  obtain ⟨u, y, args5, _, ptr5, hot⟩ := pass_exact (f := f+3*c+3) (by omega) (by omega)
    hotGen args4 ((w.frame 20 (by decide)).trans
      ((v.frame 20 (by rw [mem_event]; omega)).trans one2)) full' zero'
    ((w.frame 212 (by decide)).trans ptr3)
  obtain ⟨sp, sq, sv, sw, sy⟩ := footprint f c h N
  have all := ((((p.enlarge sp).seq (q.enlarge sq)).seq (v.enlarge sv)).seq
    (w.enlarge sw)).seq (y.enlarge sy)
  refine ⟨u, all, args5, ?_, ?_, ?_, ?_⟩
  · rw [y.frame 150 (by rw [mem_region]; omega), w.frame 150 (by decide),
      v.frame 150 (by rw [mem_event]; omega), q.frame 150 (by rw [mem_region]; omega), base]
  · rw [y.frame 151 (by rw [mem_region]; omega), total]
  · rw [ptr5, show f+3*c+3+3*(c*h*N) = f+3*count c h N by unfold count; omega]
  · rw [requests_eq, encode_append]
    apply join_words
    · refine prefix_keep ?_ y.frame ?_
      · refine prefix_keep ?_ w.frame ?_
        · rw [encode_append]
          apply join_words
          · apply prefix_keep cold v.frame
            intro i lo hi
            rw [encode_length, List.length_map, List.length_range] at hi
            rw [mem_event]
            omega
          · rw [encode_length, List.length_map, List.length_range]
            exact mid
        · intro i lo _
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
      · intro i lo hi
        rw [encode_length, List.length_append, List.length_map, List.length_range,
          List.length_singleton] at hi
        rw [mem_region]
        omega
    · rw [encode_length, List.length_append, List.length_map, List.length_range,
        List.length_singleton, show f+3*(c+1) = f+3*c+3 by omega]
      exact hot

theorem exact_run (hf : 258 ≤ f) (args : Inputs X c Y h N s) (free : s 212 = (f:ℤ)) :
    ∃ u, ExactRun (window X c Y h N f) text s u (ticks c h N) (writes f (count c h N)) ∧
      Result X c Y h N f u :=
  exact_in (limits hf) hf (by simp only [window]; omega) args free

theorem runs (hf : 258 ≤ f) (args : Inputs X c Y h N s) (free : s 212 = (f:ℤ)) :
    Runs (window X c Y h N f) text s (ticks c h N) (writes f (count c h N)) (Result X c Y h N f) := by
  obtain ⟨_, path, out⟩ := exact_run hf args free
  exact path.runs out

/-- High words outside the allocated interval and the caller's live low ports. -/
structure Preserved (f T : ℕ) (s u : Memory) : Prop where
  saved : ∀ i, i = 105 ∨ i = 110 ∨ i = 111 ∨ (115 ≤ i ∧ i ≤ 132) ∨ (220 ≤ i ∧ i ≤ 255) →
    u i = s i
  earlier : ∀ i, 257 ≤ i → i < f → u i = s i
  later : ∀ i, f+3*T ≤ i → u i = s i

theorem preserved (hf : 258 ≤ f) (fr : SameOutside (writes f n) s u) : Preserved f n s u := by
  constructor
  · intro i hi
    exact fr i (by rw [mem_writes]; omega)
  · intro i lo hi
    exact fr i (by rw [mem_writes]; omega)
  · intro i hi
    exact fr i (by rw [mem_writes]; omega)

#print axioms exact_run
#print axioms runs
#print axioms preserved

end CVPRelease.TurnTable
