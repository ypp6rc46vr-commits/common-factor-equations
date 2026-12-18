import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.AdjoinRoot

namespace Column119
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type} [Field K] (H : K[X])

-- Most recently appended block first. Inside a block keep the increasing order.
def shifts (F : K[X]) (w : ℕ) : List (AdjoinRoot H) :=
  List.ofFn fun j : Fin w => AdjoinRoot.mk H (X ^ j.val * F)

def cols : List (K[X] × ℕ) → List (AdjoinRoot H)
  | [] => []
  | (F,w) :: rest => shifts H F w ++ cols rest

def divisor : List (K[X] × ℕ) → K[X]
  | [] => H
  | (F,_) :: rest => GCDMonoid.gcd (divisor rest) F

def Exact : List (K[X] × ℕ) → Prop
  | [] => True
  | (F,w) :: rest => Exact rest ∧
      w = (divisor H rest).natDegree - (divisor H ((F,w)::rest)).natDegree

def LI (l : List (AdjoinRoot H)) : Prop := LinearIndependent K l.get

end
end Column119
