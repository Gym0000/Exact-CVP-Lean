import ExactCVP.ReleaseSimulation

/-!
# A program transformer for embedding an unmodified guest instruction list

The stride is static, not a promise about dynamic runtime. Direct and
indirect operands use the same scratch bank. A jump outside the guest
targets the return point rather than the surrounding host program.
-/
namespace CVPRelease.Compile
open LinftySVP.Algorithm CVPRelease.Guest CVPRelease.Simulation

def dest (d : ℕ) : Program := [.const 223 (↑(2*d : ℕ)), .add 223 220 223]
def operand (r i : ℕ) : Program := [.const 225 (↑(2*i : ℕ)), .add 225 220 225, .load r 225]
def indirect (pc r : ℕ) : Program :=
  [.add r 226 226, .jmpPos 226 (pc+3), .const r 0, .add r 220 r]
def nop : Instr := .const 239 0
def fill (xs : Program) := xs ++ List.replicate (stride-xs.length) nop

def binary (d a b : ℕ) (op : Instr) : Program :=
  operand 226 a ++ operand 227 b ++ [op] ++ dest d ++ logWrite

def body (base : ℕ) (G : Program) (pc : ℕ) : Instr → Program
  | .const d v => [.const 224 v] ++ dest d ++ logWrite
  | .add d a b => binary d a b (.add 224 226 227)
  | .sub d a b => binary d a b (.sub 224 226 227)
  | .mul d a b => binary d a b (.mul 224 226 227)
  | .ediv d a b => binary d a b (.ediv 224 226 227)
  | .emod d a b => binary d a b (.emod 224 226 227)
  | .load d a => (operand 226 a ++ indirect (pc+3) 225 ++ [.load 224 225] ++ dest d) ++ logWrite
  | .store a b => (operand 226 a ++ indirect (pc+3) 223 ++ operand 224 b) ++ logWrite
  | .jmpPos a j => operand 226 a ++ [.jmpPos 226 (location base G j)]
  | .randBit d => [.randBit 224] ++ dest d ++ logWrite
  | .halt => [.jmpPos 222 (boundary base G.length)]

def block (base : ℕ) (G : Program) (i : ℕ) (op : Instr) : Program :=
  fill (body base G (boundary base i) op)

def emit (base : ℕ) (G : Program) : ℕ → Program → Program
  | _, [] => []
  | i, op :: xs => block base G i op ++ emit base G (i+1) xs

def program (base : ℕ) (G : Program) : Program := emit base G 0 G

theorem size_limit (base : ℕ) (G : Program) (pc : ℕ) (op : Instr) :
    (body base G pc op).length ≤ stride := by
  cases op <;> simp [body, operand, indirect, binary, logWrite, dest, stride]

@[simp] theorem block_size (base : ℕ) (G : Program) (i : ℕ) (op : Instr) :
    (block base G i op).length = stride := by
  rw [block, fill, List.length_append, List.length_replicate]
  exact Nat.add_sub_of_le (size_limit ..)

theorem emit_size (base : ℕ) (G : Program) (i : ℕ) (xs : Program) :
    (emit base G i xs).length = stride * xs.length := by
  induction xs generalizing i with
  | nil => simp [emit]
  | cons op xs ih => rw [emit, List.length_append, block_size, ih, List.length_cons,
      Nat.mul_succ, Nat.add_comm]

theorem program_size (base : ℕ) (G : Program) :
    (program base G).length = 16 * G.length := emit_size base G 0 G

theorem placed_left {P c d : Program} {pc : ℕ} (atCode : Placed P pc (c++d)) :
    Placed P pc c := by
  intro i hi
  rw [atCode i (by simp; omega), List.getElem?_append_left hi]

theorem placed_right {P c d : Program} {pc : ℕ} (atCode : Placed P pc (c++d)) :
    Placed P (pc+c.length) d := by
  intro i hi
  rw [Nat.add_assoc, atCode _ (by simp; omega), List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

theorem emit_here {P G xs : Program} {base i j : ℕ} {op : Instr}
    (pl : Placed P (boundary base i) (emit base G i xs)) (fetch : xs[j]? = some op) :
    Placed P (boundary base (i+j)) (block base G (i+j) op) := by
  induction xs generalizing i j with
  | nil => simp at fetch
  | cons a xs ih =>
    rw [emit] at pl
    cases j with
    | zero =>
      have eq : a = op := Option.some.inj fetch
      subst a
      exact placed_left pl
    | succ j =>
      have next := placed_right pl
      rw [block_size, show boundary base i + stride = boundary base (i+1) by
        simp [boundary,Nat.mul_succ,Nat.add_assoc]] at next
      rw [show i+j.succ = i+1+j by omega]
      exact ih next (by simpa only [List.getElem?_cons_succ] using fetch)

theorem here {P G : Program} {base i : ℕ} {op : Instr}
    (pl : Placed P base (program base G)) (fetch : G[i]? = some op) :
    Placed P (boundary base i) (block base G i op) := by
  have h : Placed P (boundary base 0) (emit base G 0 G) := by
    simpa only [boundary, Nat.mul_zero, Nat.add_zero, program] using pl
  simpa only [Nat.zero_add] using emit_here h fetch

end CVPRelease.Compile
