import Std

/-! Local obstructions for the four corner problem after clearing denominators. -/
namespace Batch102

def square (m n : Nat) : Bool :=
  (List.range m).any fun r => r*r % m == n % m

def passes (m a b d : Nat) : Bool :=
  [a, a+m-d].all fun x => [b, b+m-d].all fun y => square m (x*x+y*y)

def test (m : Nat) (f : Nat → Nat → Nat → Bool) : Bool :=
  (List.range m).all fun a => (List.range m).all fun b =>
    (List.range m).all fun d => !(passes m a b d) || f a b d

set_option maxHeartbeats 0 in
theorem parity : test 8 (fun a b d =>
    (a%2 == 0 && b%2 == 0 && d%2 == 0) || d%4 == 0) = true := by
  decide +kernel

theorem third : test 3 (fun _ _ d => d == 0) = true := by
  decide +kernel

#print axioms parity
#print axioms third
end Batch102
