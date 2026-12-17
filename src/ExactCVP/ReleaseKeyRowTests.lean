import ExactCVP.ReleaseKeyRowPlaced

/-!
# Closed physical regression cases

Each case below constructs a finitely supported input memory, invokes the
physical run theorem and checks all destination words. Unused cells below
512 contain -77, including the control word and the entire destination.
-/

namespace CVPRelease.KeyRow

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.CircleKeys
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace Tests

def exampleRow (d m j : ℕ) (x : Vec (15*d+m)) (M : Maps (15*d) m) : Request :=
  ⟨d,m,j,x,M,300,340,400⟩

private def cell (a : Request) (p : ℕ) : ℤ :=
  if p = 210 then a.d
  else if p = 211 then a.m
  else if p = 212 then a.j
  else if p = 213 then a.src
  else if p = 214 then a.mat
  else if p = 215 then a.dst
  else if hx : 300 ≤ p ∧ p-300 < a.n then a.x ⟨p-300, hx.2⟩
  else if hm : 340 ≤ p ∧ (p-340)/a.m < a.rows ∧ (p-340)%a.m < a.m then
    (a.M ⟨_,hm.2.1⟩ ⟨_,hm.2.2⟩).val
  else -77

noncomputable def image (a : Request) : Memory :=
  Finsupp.onFinset (Finset.range 512) (fun p => if p < 512 then cell a p else 0)
    (by intro p hp; simp only [Finset.mem_range]; by_contra hn; simp [hn] at hp)

def window (a : Request) : Window := ⟨258, 512, a.width, by decide⟩

private theorem fixture {a : Request} (src : a.src = 300) (mat : a.mat = 340)
    (dst : a.dst = 400) (n : a.n ≤ 40) (size : a.rows * a.m ≤ 60) :
    Layout a (window a) ∧ Stored a (image a) := by
  constructor
  · refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, le_rfl⟩
    · change a.src + a.n ≤ 512
      omega
    · change a.mat + a.rows * a.m ≤ 512
      omega
    · change a.dst + a.n ≤ 512
      omega
    · exact apart_disjoint (Or.inr (by omega))
    · exact apart_disjoint (Or.inr (by omega))
  · constructor
    · simp [image, cell]
    · simp [image, cell]
    · simp [image, cell]
    · simp [image, cell]
    · simp [image, cell]
    · simp [image, cell]
    · intro i
      rw [src, image, Finsupp.onFinset_apply, ite_eq_left (by omega)]
      unfold cell
      split_ifs <;> first | omega | simp
    · intro i k
      have off := flat_bound i k
      have hdiv : (i.val * a.m + k.val) / a.m = i.val := by
        rw [Nat.add_comm, Nat.mul_comm i.val, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt k.isLt, zero_add]
      have hmod : (i.val * a.m + k.val) % a.m = k.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
      rw [mat, image, Finsupp.onFinset_apply, ite_eq_left (by omega)]
      unfold cell
      have e : 340 + i.val * a.m + k.val - 340 = i.val * a.m + k.val := by omega
      have hd := (congrArg (· / a.m) e).trans hdiv
      have hm := (congrArg (· % a.m) e).trans hmod
      split_ifs <;> try omega
      exact congrArg₂ (fun i k => ((a.M i k).val : ℤ)) (Fin.ext hd) (Fin.ext hm)

/-- All expected words must be present in the return memory. -/
def Check (a : Request) (xs : List ℤ) : Prop :=
  xs.length = a.n ∧ Runs (window a) text (image a) a.ticks (writes a)
    (fun u => Result a (image a) u ∧ WordsAt u a.dst xs)

private theorem check {a : Request} {xs : List ℤ} (src : a.src = 300) (mat : a.mat = 340)
    (dst : a.dst = 400) (n : a.n ≤ 40) (size : a.rows * a.m ≤ 60)
    (values : List.ofFn a.key = xs) : Check a xs := by
  obtain ⟨l,h⟩ := fixture src mat dst n size
  subst xs
  exact ⟨List.length_ofFn, (run_ticks l h).result (fun _ _ hu => ⟨hu, hu.words⟩)⟩

def signed (j : ℕ) := exampleRow 1 2 j
  (fun i => if i.val = 15 then 5 else if i.val = 16 then -2 else if i.val = 0 then -1 else -3)
  (fun i k => if k.val = 0 then (if i.val ≤ 1 then 1 else 0)
              else (if i.val = 1 then 0 else 1))

theorem root : Check (signed 0) [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0] := by
  apply check rfl rfl rfl (by decide) (by decide)
  decide

def firstWords : List ℤ := [0,0,3,3,3,3,3,3,3,3,3,3,3,1,1,1,0]

private theorem first_values : List.ofFn (signed 1).key = firstWords := by decide

theorem first : Check (signed 1) firstWords :=
  check (a := signed 1) rfl rfl rfl (by decide) (by decide) first_values

/-- A complete turn has no exceptional prefix. -/
theorem fullTurn : Check (signed 3) [0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,0] := by
  apply check rfl rfl rfl (by decide) (by decide)
  decide

/-- After three full turns exactly the first row uses modulus 32. -/
theorem wrapped : Check (signed 34) [28,8,15,15,15,15,15,15,15,15,15,15,15,15,15,1,0] := by
  apply check rfl rfl rfl (by decide) (by decide)
  decide

/-- One residual block at d = 2 doubles exactly the first two divisors. -/
def doubleBlock := exampleRow 2 1 4 (fun i => if i.val = 30 then 1 else 0) (fun _ _ => 1)

theorem scaledCut : Check doubleBlock ([7,7] ++ List.replicate 28 3 ++ [1]) := by
  apply check rfl rfl rfl (by decide) (by decide)
  decide

def noColumns := exampleRow 1 0 1 (fun _ => -1) (fun _ k => Fin.elim0 k)

theorem emptyProduct : Check noColumns [3,3,3,3,3,3,3,3,3,3,3,3,3,1,1] := by
  apply check rfl rfl rfl (by decide) (by decide)
  decide

def auxiliary (j : ℕ) := exampleRow 0 3 j
  (fun i => if i.val = 0 then -1 else if i.val = 1 then -2 else 3)
  (fun i => Fin.elim0 i)

/-- No restriction on the auxiliary level, even with a fixed address ceiling. -/
theorem aux (j : ℕ) : Check (auxiliary j) [1,0,1] := by
  apply check (a := auxiliary j) rfl rfl rfl (show 3 ≤ 40 by decide) (show 0 ≤ 60 by decide)
  have eq := RouteKey.vectorKey_aux (m := 3) (n := 3) (auxiliary j).M (Shear.order 0 3)
    j (auxiliary j).x
  exact (congrArg (fun v : Vec 3 => List.ofFn v) eq).trans (by rfl)

def empty (j : ℕ) := exampleRow 0 0 j (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

theorem emptyRow (j : ℕ) : Check (empty j) [] := by
  apply check (a := empty j) rfl rfl rfl (show 0 ≤ 40 by decide) (show 0 ≤ 60 by decide)
  rfl

theorem dirty : image (signed 1) 41 = -77 ∧ image (signed 1) 256 = -77 ∧
    image (signed 1) 400 = -77 := by
  simp only [image, Finsupp.onFinset_apply]
  decide

/-- A caller with a prefix and a real instruction at the return address. -/
noncomputable def caller : Program := (List.replicate 7 .halt ++ code 7) ++ [.halt]

noncomputable def initial : State where
  mem := image (signed 1)
  pc := 7
  time := 19
  peak := space (image (signed 1))
  halted := false

/-- The level-one signed example at address 7 returns live at address 86. -/
theorem placed : ∃ stop k, Execution (signed 1) 512 caller initial stop k ∧
    stop.pc = 86 ∧ WordsAt stop.mem 400 firstWords ∧ stop.mem 255 = -77 := by
  obtain ⟨l,h⟩ := fixture (a := signed 1) rfl rfl rfl (by decide) (by decide)
  have atEntry : At caller 7 (code 7) :=
    (At.self caller).left.right
  obtain ⟨stop,k,e⟩ := keyRow_placed (start := initial) l h rfl atEntry
  have out := e.result.words
  rw [first_values] at out
  refine ⟨stop, k, e, e.pc, out, (e.result.kept 255 (by decide) (by decide)).trans ?_⟩
  change image (signed 1) 255 = -77
  simp only [image, Finsupp.onFinset_apply]
  decide

end Tests
end CVPRelease.KeyRow
