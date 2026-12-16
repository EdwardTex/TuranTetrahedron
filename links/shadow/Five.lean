namespace Five
def bit (n i : Nat) : Int := ((n / 2^i) % 2 : Nat)
def flag (k t r p q : Int) : Int :=
  if k = 0 then p
  else if k = 1 then ((if t = 2 then 2 else 0) + (if r = 2 then 1 else 0))*p
  else if k = 2 then (if t = 2 ∧ r = 0 then 2*q else 0) +
    (if t = 3 ∧ r = 1 then p else 2*p)
  else (if t = 1 ∨ (t = 2 ∧ r = 0) then 1 else 0) +
    (if r = 1 then -1 else if r = 2 then 1 else 0)
def score (n : Nat) : Int :=
  let x := bit n
  let K := (x 0+x 1-2*x 0*x 1)*x 4+2*x 10
  let R := 5*x 15-x 2*x 3-(x 2+x 3)*x 9
  let u := fun k => flag k (x 2+x 5+x 7) (x 11+x 13+x 16) (x 16-x 13) (x 2-x 5)
  let v := fun k => flag k (x 3+x 6+x 8) (x 12+x 14+x 17) (x 17-x 14) (x 3-x 6)
  36*K*R + 84*(1-x 0)*x 1*x 4*u 0*v 0 +
    63*x 0*x 1*x 4*(1-x 10)*u 1*v 1 + x 10*(33*u 2*v 2 + 8*u 3*v 3)
def ok (s : List Nat) : Bool := decide ((s.map score).sum ≤ 0)
end Five
