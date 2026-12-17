module

public import RSA.RAM.Lib.Frame

@[expose] public section

namespace RSA.RAM.Lib.Scalar

def zzMeter (x : ℤ × ℤ) := RSA.Skeleton.zsize x.1 + RSA.Skeleton.zsize x.2

def qqMeter (x : ℚ × ℚ) := RSA.Skeleton.qsize x.1 + RSA.Skeleton.qsize x.2

inductive QB where
  | add | sub | mul | div

def QB.val : QB → ℚ → ℚ → ℚ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

end RSA.RAM.Lib.Scalar
