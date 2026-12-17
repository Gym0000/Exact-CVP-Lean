import RSA.RAM.Lib.Compose.Loop
import LinftySVP.Algorithm.Specification
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

def ids {u : ℕ} (f : Fin u → ℕ) (c : ℕ) : List (Fin u) :=
  (List.finRange u).filter fun i => f i == c

def pairs {u : ℕ} (C : ℕ) (f g : Fin u → ℕ) :=
  (List.range C).flatMap fun c => (ids f c).product (ids g c)

def cost {u : ℕ} (C : ℕ) (f g : Fin u → ℕ) : ℕ :=
  ∑ c ∈ Finset.range C, (ids f c).length * (ids g c).length

def tag (b : Bool) : ℤ := if b then 2 else 1

def Tagged (m : Memory) (addr : ℕ) (xs : List Bool) : Prop :=
  ∀ i : Fin xs.length, m (addr+i.val) = tag (xs.get i)

def KeysAt {u : ℕ} (m : Memory) (p : ℕ) (f : Fin u → ℕ) : Prop :=
  ∀ i, m (p+i.val) = (f i : ℤ)

def Hist {u : ℕ} (m : Memory) (p C : ℕ) (f : Fin u → ℕ) : Prop :=
  ∀ c < C, m (p+c) = ((ids f c).length : ℤ)

def SortedAt {u : ℕ} (m : Memory) (p C : ℕ) (f : Fin u → ℕ) : Prop :=
  Hist m p C f ∧ ∀ c < C, ∃ o : ℕ, o + (ids f c).length ≤ u ∧
    m (p+C+c) = (o : ℤ) ∧ ∀ i : Fin (ids f c).length,
    m (p+C+C+o+i.val) = (((ids f c).get i).val : ℤ)

def PairsAt {u : ℕ} (m : Memory) (p : ℕ) (xs : List (Fin u × Fin u)) : Prop :=
  ∀ i : Fin xs.length, m (p+2*i.val) = ((xs.get i).1.val : ℤ) ∧
    m (p+2*i.val+1) = ((xs.get i).2.val : ℤ)

def pack (xs : List Bool) : ℕ := xs.foldl (fun a b => 2*a + b.toNat) 0
def dot {n : ℕ} (row x : Fin n → Bool) : Bool :=
  decide ((∑ j : Fin n, (row j).toNat * (x j).toNat) % 2 = 1)
def hash {k n : ℕ} (a : Fin k → Fin n → Bool) (x : Fin n → Bool) : ℕ :=
  pack (List.ofFn fun j => dot (a j) x)
def mask {k : ℕ} (e : Fin k → Bool) : ℕ := pack (List.ofFn e)
def flat {a b : ℕ} (x : Fin a → Fin b → Bool) : List Bool :=
  (List.ofFn fun i => List.ofFn (x i)).flatten
def unary (a : ℕ) := List.replicate a true ++ [false]
def header (u n k : ℕ) (q : List Bool) : List Bool :=
  List.replicate 256 false ++ unary u ++ unary n ++ unary k ++ unary q.length ++ q
def raw {u n k : ℕ} (q : List Bool) (e : Fin k → Bool) (a : Fin k → Fin n → Bool)
    (x : Fin u → Fin n → Bool) : List Bool :=
  header u n k q ++ List.ofFn e ++ flat a ++ flat x

def desc (m : Memory) (u n k Q ep ap xp l r h j out : ℕ) : Prop :=
  m 201 = (n:ℤ) ∧ m 202 = (u:ℤ) ∧ m 203 = (k:ℤ) ∧ m 204 = ((2^k:ℕ):ℤ) ∧
  m 205 = (Q:ℤ) ∧ m 206 = (ep:ℤ) ∧ m 207 = (ap:ℤ) ∧ m 208 = (xp:ℤ) ∧
  m 209 = (l:ℤ) ∧ m 210 = (r:ℤ) ∧ m 211 = (h:ℤ) ∧ m 212 = (j:ℤ) ∧ m 213 = (out:ℤ)
end Pilot.B
