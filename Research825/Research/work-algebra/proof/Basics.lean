import Table
namespace E677

/-- Extract a nine-bit table entry, then embed it in the legal range. -/
def val (y x : Nat) : Nat := ((row y >>> (9*x)) % 512) % 377
def op (y x : Fin 377) : Fin 377 :=
  ⟨val y.val x.val, Nat.mod_lt _ (by decide : 0 < 377)⟩
def test (y x : Nat) : Bool := Nat.beq (val y (val x (val (val y x) y))) x

/-- Boolean conjunction over 0, ..., n-1. -/
def check (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && check p n

def allRow (y : Nat) : Bool := check (test y) 377

end E677
